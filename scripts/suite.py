#!/usr/bin/env python3
"""Test all parsable word predicates in Walnut's main Java integration suite.

Read only single-line def/eval string literals. Never execute Java source.
Unrecognized syntax, unsupported word files and non-word cases are counted
separately. The exact Lean statements are saved for inspection.
"""

from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import time

from bundle import ROOT
from measure import measured
from walnutlean.generate import Plan, Sequence

HASH = 'd2430c0622317f55d4c5093dcbf60b27d4c5a93c43d4b3c3264f5aa7b0c3e96e'
LINE = re.compile(r'^\s*L\.add\("(?:eval|def)\s+(\w+)\s+\\"([^"\\]+)\\"[:;]+"\);')
COVER = re.compile(r'((?:pair|triple|lower|suffix)Cover|Carry\.graph) (\d+) (\d+) ')


def cases(home):
    path = home/'src/test/java/Main/IntegrationTest.java'
    if sha256(path.read_bytes()).hexdigest() != HASH:
        raise ValueError('use the pinned Walnut checkout for this comparison')
    counts, result = Counter(), []
    for i, line in enumerate(path.read_text().splitlines(), 1):
        match = LINE.match(line)
        if not match:
            continue
        name, q = match.groups()
        counts['literals'] += 1
        try:
            p = Plan(q)
        except ValueError:
            counts['syntax'] += 1
            continue
        keys = {v.f.args[0] for v in p.nodes.values() if v.f.op in ('seq', 'letter')}
        if not keys:
            counts['no_word'] += 1
            continue
        try:
            words = {k: Sequence.load(home/'Word Automata Library'/(k+'.txt'))
                     for k in sorted(keys)}
        except (OSError, ValueError):
            counts['word_file'] += 1
            continue
        result.append((i, name, q, words))
    counts['selected'] = len(result)
    return dict(counts), result


def stats(proof):
    covers = [(kind, int(n), int(r)) for kind, n, r in COVER.findall(proof)]
    return {'bytes': len(proof.encode()), 'edges': sum(r << n for _, n, r in covers),
            'projections': [(-r if kind == 'suffixCover' else r)
                            for kind, _, r in covers if kind in ('suffixCover', 'lowerCover')]}


def report(**fields):
    print(json.dumps(fields), flush=True)


def trial(args, line, name, q, words):
    dest = args.dir/name
    dest.mkdir(exist_ok=True, parents=True)
    plan = Plan(q)
    seconds = plan.run(args.walnut, words, keep=dest)
    report(case=name, line=line, phase='trace', wall_s=round(seconds, 3),
           states=[len(v.machine.rows) for v in plan.nodes.values()])
    choices = [('prefix', plan, 'prefix'), ('auto', plan, 'auto')]
    if args.carry:
        direct = Plan(q, carry=True)
        if direct.normal != plan.normal:
            seconds = direct.run(args.walnut, words, keep=dest/'carry')
            report(case=name, line=line, phase='carry', wall_s=round(seconds, 3),
                   states=[len(v.machine.rows) for v in direct.nodes.values()])
            if direct.root.machine != plan.root.machine or direct.original != plan.original:
                raise ValueError('expected the same answer table and original formula')
        else:
            direct = plan
        choices = [('auto', plan, 'auto'), ('carry', direct, 'auto')]
    if line % 2:
        choices.reverse()
    mini = Plan(q, miniscope=True)
    if mini.rules and not args.carry:
        seconds = mini.run(args.walnut, words, keep=dest/'miniscope')
        report(case=name, line=line, phase='miniscope', wall_s=round(seconds, 3),
               states=[len(v.machine.rows) for v in mini.nodes.values()])
        choices.append(('miniscope', mini, 'auto'))

    done = {}
    for label, job, strategy in choices:
        start = time.perf_counter()
        src = job.lean('Suite.'+name, words, strategy=strategy)
        cost = round(time.perf_counter()-start, 3)
        if src in done:
            report(case=name, phase='same', variant=label, identical_to=done[src])
            continue
        done[src] = label
        path = dest/(label+'.lean')
        path.write_text(src+('\n#print axioms Suite.'+name+
                             ('.query\n' if len(job.root.machine.rows) == 1 else '.query_spec\n')))
        report(case=name, phase='render', variant=label, wall_s=cost, **stats(src))
    labels = list(done.values())
    for r in range(args.runs):
        for label in labels:
            path = dest/(label+'.lean')
            log = path.with_suffix('.log')
            with log.open('w') as out:
                timing = measured(['lean', '-j1', '-DwarningAsError=true', '-DautoImplicit=false',
                                   str(path)], cwd=ROOT, stdout=out)
            results = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log.read_text())
            axioms = {x.strip() for result in results for x in result.split(',')}
            if not results or axioms - {'propext', 'Quot.sound', 'Classical.choice'}:
                raise ValueError('missing or unexpected axioms')
            report(case=name, phase='lean', variant=label, run=r+1, **timing)
        labels.reverse()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--walnut', type=Path, required=True)
    p.add_argument('--case', action='append', help='optional case selector, e.g. test169')
    p.add_argument('--carry', action='store_true',
                   help='compare auto with and without carry certificates')
    p.add_argument('--runs', type=int, default=1)
    p.add_argument('--dir', type=Path, default=ROOT/'build/suite')
    args = p.parse_args()
    if args.runs < 1:
        p.error('expected a positive --runs')
    args.dir = args.dir.resolve()
    counts, selected = cases(args.walnut)
    report(phase='filter', **counts)
    if args.case and set(args.case) - {row[1] for row in selected}:
        p.error('unknown test or outside the supported set')
    failures = 0
    for row in selected:
        if args.case and row[1] not in args.case:
            continue
        try:
            trial(args, *row)
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as e:
            failures += 1
            report(case=row[1], phase='failure', reason=str(e)[-500:])
    if failures:
        raise SystemExit(f'{failures} failure(s), inspect the logs under {args.dir}')


if __name__ == '__main__':
    main()

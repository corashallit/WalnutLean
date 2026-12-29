#!/usr/bin/env python3
"""Compare the existing and packed checkers using identical Walnut answers.

For each offset, a single Walnut batch supplies all tables. Both exports
use the same carry certificates below the last existential quantifier.
"""

import argparse
import json
from pathlib import Path
import re
import subprocess
import time

import numpy as np

from bulk import proof, reverse
from bundle import ROOT
from measure import measured
from walnutlean.columns import programs
from walnutlean.generate import Plan, Sequence


def run(args, name, path, offset):
    tag = name + str(offset)

    def report(phase, **row):
        print(json.dumps(dict(word=name, offset=offset, phase=phase, **row)), flush=True)

    words = {name: Sequence.load(path)}
    source = f'a={offset} & {name}[x]!={name}[x+a]'
    large = Plan(f'Ea ({source})', carry=True)
    seconds = large.run(args.walnut, words, walnut_strategy='Brz', timeout=args.timeout)
    small = Plan(source, carry=True)
    for key, node in small.nodes.items():
        node.machine = large.nodes[key].machine
    if small.root.order != ('a', 'x') or small.root.machine != large.root.children[0].machine:
        raise ValueError('source table did not match')
    a, b = small.root.machine, large.root.machine
    z, o = np.asarray(b.rows).T
    final = np.asarray(b.final)
    report('walnut', wall_s=round(seconds, 3), source=len(a.rows), answer=len(b.rows))
    try:
        count = len(reverse(a, (z, o), final, args.max_nodes)[0])
    except ValueError:
        report('limit', budget=args.max_nodes)
        return
    route_sizes = list(map(len, programs(z, o, True)))
    report('graph', nodes=count, moves=route_sizes)
    if args.scan:
        return
    variants = args.variant or ['ordinary', 'general']
    files = []
    for variant in variants:
        start = time.perf_counter()
        ns = 'Comparison.' + tag
        if variant == 'ordinary':
            main = 'query' if len(b.rows) == 1 else 'query_spec'
            src = large.lean(ns, words, strategy='auto') + f'\n#print axioms {ns}.{main}\n'
        else:
            src = proof(small, words, (z, o, final), ns, general=variant == 'general',
                        budget=args.max_nodes)
        f = args.dir / (tag + '_' + variant + '.lean')
        f.write_text(src)
        files.append((variant, f))
        report('export', variant=variant, bytes=f.stat().st_size,
               wall_s=round(time.perf_counter()-start, 3))

    for i in range(args.runs):
        k = i % len(files)
        for variant, path in files[k:] + files[:k]:
            log = path.with_suffix('.log')
            with log.open('w') as out:
                cost = measured(['lean', '-j1', '-DautoImplicit=false', '-DwarningAsError=true',
                                 str(path)], cwd=ROOT, stdout=out)
            reports = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log.read_text())
            axioms = {x.strip() for row in reports for x in row.split(',')}
            if not reports or axioms - {'propext', 'Classical.choice', 'Quot.sound'}:
                raise ValueError(f'missing or unexpected axioms in {log}')
            report('lean', variant=variant, run=i+1, **cost)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--walnut', type=Path, required=True)
    p.add_argument('--word', action='append', metavar='NAME[=PATH]')
    p.add_argument('--offset', type=int, action='append', required=True)
    p.add_argument('--variant', action='append', choices=['ordinary', 'general', 'short'])
    p.add_argument('--dir', type=Path, default=ROOT/'build/bulk-trials')
    p.add_argument('--runs', type=int, default=1)
    p.add_argument('--max-nodes', type=int, default=1024)
    p.add_argument('--timeout', type=int, default=180)
    p.add_argument('--scan', action='store_true', help='count states only')
    args = p.parse_args()
    args.dir = args.dir.resolve()
    args.dir.mkdir(parents=True, exist_ok=True)
    if args.runs < 1 or args.max_nodes < 1 or min(args.offset) <= 0:
        p.error('positive offsets, runs and node budget required')
    for word in args.word or ['T']:
        name, sep, filename = word.partition('=')
        if not re.fullmatch('[A-Z][A-Za-z0-9]*', name):
            p.error('invalid word name')
        path = Path(filename) if sep else args.walnut/'Word Automata Library'/(name+'.txt')
        for offset in args.offset:
            run(args, name, path, offset)


if __name__ == '__main__':
    main()

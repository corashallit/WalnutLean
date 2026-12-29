#!/usr/bin/env python3
"""Run the isolated, deduplicated predicates of papers.py under a fixed budget.

Use on Linux under lake env. The parent starts a fresh process group for
each trial so one timeout covers Java, Python and Lean together.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
import tempfile
import time

from bundle import ROOT
from paper_chains import NamedTrial, chains
from papers import distinct, sources
from suite import stats
from walnutlean.generate import Plan, Sequence


def word(key, e, corpus, home, dest):
    if key == 'T' or (key == 'P' and 'circ-' in e.path):
        return Sequence.load(home/'Word Automata Library'/(key+'.txt'))
    if key in ('RS', 'PD', 'P'):
        text = corpus[f'Papers/{key}.txt']
    elif key in ('T1', 'VTM', 'HN', 'Q', 'GAB'):
        text = corpus[key+'.txt']
    else:
        # The six number theory worksheets put the input before the
        # command and the answer afterwards. Read only the input table.
        before = corpus[e.path].split('The Walnut command is')[0]
        if f'{key}.txt file for Walnut' not in before or before.count('msd_2') != 1:
            raise ValueError(f'missing table for {key}')
        text = before[before.index('msd_2'):]
    target = dest/(key+'.txt')
    target.write_text(text.strip()+'\n')
    return Sequence.load(target)


def resolve(e, corpus, home, dest, plan):
    keys = {v.f.args[0] for v in plan.nodes.values() if v.f.op in ('letter', 'letters', 'seq')}
    return {k: word(k, e, corpus, home, dest) for k in sorted(keys)}


def worker(args, corpus, i, variant, output):
    if variant == 'inline':
        job = NamedTrial(list(chains(corpus))[i-1])
        case = job.source
    else:
        case = distinct(corpus)[i-1]
        job = Plan(case.body, carry=variant == 'carry')
    result = dict(number=i, file=case.path, line=case.line, name=case.name,
                  kind=case.kind, variant=variant, tracks=len(job.root.order))

    def update(phase, **fields):
        result.update(stage=phase, **fields)
        print(json.dumps(result), flush=True)

    update('input')
    seqs = resolve(case, corpus, args.walnut, output, job)
    update('walnut', words={k: len(v.rows) for k, v in seqs.items()})
    seconds = job.run(args.walnut, seqs, keep=output, timeout=args.timeout+5)
    final = job.root.machine
    answer = 'table' if len(final.rows) > 1 else str(final.final[0]).lower()
    update('render', walnut_s=round(seconds, 3), states=len(final.rows), answer=answer,
           largest=max(len(t.machine.rows) for t in job.nodes.values()),
           root_sha256=sha256(repr(final).encode()).hexdigest())
    # Keep very large untrusted witnesses from exhausting the host.
    prior = resource.getrlimit(resource.RLIMIT_AS)
    resource.setrlimit(resource.RLIMIT_AS, (3 << 30, prior[1]))
    start = time.perf_counter()
    source = job.lean('Study.Q'+str(i), seqs, strategy='auto')
    resource.setrlimit(resource.RLIMIT_AS, prior)
    claim = 'query_spec' if answer == 'table' else 'query'
    proof = output/'Trial.lean'
    proof.write_text(source+f'\n#print axioms Study.Q{i}.{claim}\n')
    info = stats(source)
    update('lean', render_s=round(time.perf_counter()-start, 3),
           edges=info['edges'], bytes=info['bytes'])
    log = output/'lean.log'
    start = time.perf_counter()
    with log.open('w') as out:
        subprocess.run(['lean', '-j1', '-M3000', '-DwarningAsError=true', '-DautoImplicit=false',
                        str(proof)], cwd=ROOT, stdout=out, stderr=subprocess.STDOUT, check=True)
    matches = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log.read_text())
    axioms = {x.strip() for m in matches for x in m.split(',')}
    if not matches or axioms - {'propext', 'Quot.sound', 'Classical.choice'}:
        raise ValueError('missing or unexpected axioms')
    update('checked', lean_s=round(time.perf_counter()-start, 3))


def trial(args, pair):
    i, variant = pair
    folder = args.dir/str(i)/variant
    folder.mkdir(parents=True, exist_ok=True)
    start = time.perf_counter()
    with (folder/'trial.log').open('w') as err, tempfile.TemporaryDirectory() as tmp:
        runner = [sys.executable, str(Path(__file__).resolve()), str(args.folder),
                  '--walnut', str(args.walnut), '--dir', str(folder),
                  '--timeout', str(args.timeout), '--worker', str(i), variant]
        p = subprocess.Popen(runner, stdout=subprocess.PIPE, stderr=err, text=True,
                             env=dict(os.environ, TMPDIR=tmp),
                             start_new_session=True)
        try:
            out = p.communicate(timeout=args.timeout)[0]
            status = 'pass' if not p.returncode else 'error'
        except subprocess.TimeoutExpired:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            out = p.communicate()[0]
            status = 'timeout'
    data = json.loads(out.splitlines()[-1])
    data.update(status=status, wall_s=round(time.perf_counter()-start, 3))
    (folder/'result.json').write_text(json.dumps(data)+'\n')
    return data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder', type=Path)
    p.add_argument('--walnut', type=Path, required=True)
    p.add_argument('--dir', type=Path)
    p.add_argument('--chains', action='store_true', help='study the same-file calls separately')
    p.add_argument('--timeout', type=int, default=180)
    p.add_argument('--retry', type=Path, help='retry every timeout in a previous JSONL run')
    p.add_argument('--jobs', type=int, default=1)
    p.add_argument('--worker', nargs=2, help=argparse.SUPPRESS)
    args = p.parse_args()
    if args.jobs < 1 or args.timeout < 1:
        p.error('expected positive --timeout and --jobs')
    if not args.dir:
        name = 'chains' if args.chains else 'papers'
        args.dir = ROOT/'build'/(name + ('-retry' if args.retry else ''))
    corpus = dict(sources(args.folder))
    if args.worker:
        worker(args, corpus, int(args.worker[0]), args.worker[1], args.dir)
        return
    if not (args.walnut/'target/Walnut-all.jar').is_file():
        p.error('build the pinned Walnut checkout first')
    trials = []
    if args.chains:
        trials = [(i, 'inline') for i, _ in enumerate(chains(corpus), 1)]
    else:
        for i, e in enumerate(distinct(corpus), 1):
            a, b = Plan(e.body), Plan(e.body, carry=True)
            if a.original != b.original:
                raise ValueError('different input predicates')
            trials.append((i, 'auto' if a.normal != b.normal else 'both'))
            if a.normal != b.normal:
                trials.append((i, 'carry'))
    if args.retry:
        prior = [json.loads(s) for s in args.retry.read_text().splitlines()]
        if trials != [(r['number'], r['variant']) for r in prior]:
            p.error('supply the complete first run, with --chains if appropriate')
        trials = [trial_id for trial_id, r in zip(trials, prior) if r['status'] == 'timeout']
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for data in pool.map(lambda pair: trial(args, pair), trials):
            print(json.dumps(data), flush=True)


if __name__ == '__main__':
    main()

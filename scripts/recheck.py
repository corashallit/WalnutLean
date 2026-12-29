#!/usr/bin/env python3
"""Replay compiled declarations separately from reading and elaborating Lean.

Use the three inputs emitted by scale.py controls or compare.py. Each gets
a clean directory and exactly the same module name. leanchecker loads its
imports and uses the Lean kernel to replay the declarations in that module.
"""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from bundle import ROOT
from measure import measured

MODULE = 'WalnutLeanMeasurement'


def environment(directory):
    paths = os.environ.get('LEAN_PATH', '').split(os.pathsep)
    search = [directory, ROOT/'.lake/build/lib/lean', *(Path(p).resolve() for p in paths if p)]
    return dict(os.environ, LEAN_PATH=os.pathsep.join(dict.fromkeys(map(str, search))))


def trial(directory, commands):
    log = directory/'stdout'
    with log.open('w') as out:
        usage = measured(commands, cwd=directory, env=environment(directory), stdout=out)
    return usage, log.read_text()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('files', nargs='+', type=Path)
    parser.add_argument('--runs', type=int, default=3)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error('expected positive --runs')
    with tempfile.TemporaryDirectory() as tmp:
        files = []
        for i, src in enumerate(args.files):
            d = Path(tmp)/str(i)
            d.mkdir()
            files.append((d, src.stem))
            (d/(MODULE+'.lean')).write_bytes(src.read_bytes())
            cost, log = trial(d, ['lean', '-j1', '-o', MODULE+'.olean', MODULE+'.lean'])
            results = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log)
            axioms = {x.strip() for result in results for x in result.split(',')}
            if not results or axioms - {'propext', 'Quot.sound', 'Classical.choice'}:
                raise RuntimeError(f'unexpected or missing axiom report for {src}: {log[-500:]}')
            print(json.dumps({'source': src.stem, 'phase': 'compile', 'axioms': sorted(axioms),
                              'olean_bytes': (d/(MODULE+'.olean')).stat().st_size,
                              **cost}), flush=True)
        for i in range(args.runs):
            n = i % len(files)
            for d, name in files[n:] + files[:n]:
                cost, log = trial(d, ['leanchecker', '-v', MODULE])
                if log.strip() != 'replaying '+MODULE:
                    raise RuntimeError(f'unexpected replay output for {name}: {log[-500:]}')
                print(json.dumps({'source': name, 'phase': 'replay', 'run': i+1, **cost}),
                      flush=True)


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Generate the guarded projection and replay its proof. See docs/Factoring.md."""

import argparse
import json
from pathlib import Path
import subprocess

from bundle import ROOT
from measure import measured
from walnutlean.generate import Plan, Sequence
from walnutlean.render import choose


def guard(r):
    """Test the (r+1)-st bit following the first 1. Accept if it is absent."""
    def step(q, d):
        if q == 0:
            return 0 if d == 0 else r+1
        if q == 1:
            return r+2+d
        return q-1 if q <= r+1 else q

    return 'msd_2\n' + ''.join(
        f'\n{q} {int(q == r+3)}\n0 -> {step(q, 0)}\n1 -> {step(q, 1)}\n'
        for q in range(r+4))


def run(args, rewrite):
    r = args.k
    query = f'Ey (((y={1 << r} | y={2 << r}) & T[x]!=T[x+y]) & G[z]=@0)'
    dest = ROOT/'build'/f'guard{r}'/('factored' if rewrite else 'literal')
    dest.mkdir(parents=True, exist_ok=True)
    (dest/'G.txt').write_text(guard(r))
    (dest/'input.wal').write_text(f'def example "{query}":\n')
    words = {'T': Sequence.load(args.walnut/'Word Automata Library/T.txt'),
             'G': Sequence.load(dest/'G.txt')}
    plan = Plan(query, miniscope=rewrite)
    wall = plan.run(args.walnut, words, keep=dest, walnut_strategy='Brz' if rewrite else 'SC')
    report = {'exponent': r, 'miniscope': rewrite}
    print(json.dumps(dict(**report, phase='trace', wall_s=round(wall, 3),
                          states=[len(n.machine.rows) for n in plan.nodes.values()])), flush=True)
    node, = (n for n in plan.nodes.values() if n.f.op == 'ex' and n.f.args[0] == 'y')
    for strategy in (['auto'] if rewrite else ['prefix', 'suffix']):
        source = node.children[0].machine
        side, graph, _ = choose(source, node.machine, strategy)
        proof = plan.lean(f'Examples.Guard{r}Data', words, strategy=strategy)
        path = dest/f'{strategy}.lean'
        path.write_text(proof)
        if rewrite and r == 48:
            if (ROOT/'Examples/Guard48Data.lean').read_bytes() != path.read_bytes():
                raise ValueError('regenerated proof differs from Guard48Data.lean')
        timing = measured(['lean', '-j1', '-DwarningAsError=true', '-DautoImplicit=false',
                           str(path)], cwd=ROOT, stdout=subprocess.PIPE)
        print(json.dumps(dict(**report, phase='lean', direction=side,
                              source=len(source.rows), answer=len(node.machine.rows),
                              rows=len(graph.nodes), bytes=len(proof.encode()), **timing)),
              flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--walnut', type=Path, required=True)
    p.add_argument('--k', type=int, default=48)
    p.add_argument('--compare', action='store_true',
                   help='also enumerate both exponential graphs (try --k 4)')
    args = p.parse_args()
    if args.k < 0:
        p.error('expected a nonnegative exponent')
    if args.compare:
        run(args, False)
    run(args, True)


if __name__ == '__main__':
    main()

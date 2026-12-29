#!/usr/bin/env python3
"""Certify a large binary answer to a two-track projection.

The small input gets an ordinary WalnutLean proof. For the large answer
supply a complete Walnut Result/*.txt, ask Walnut, or generate the same
Thue-Morse example locally. NumPy is only used in the untrusted exporter.
"""

import argparse
from pathlib import Path
import re
import sys

import numpy as np

from bundle import bundle
from walnutlean import render, walnut
from walnutlean.columns import literal, packed, planes, programs
from walnutlean.formula import lean_name
from walnutlean.generate import Plan, Sequence
from walnutlean.machines import padding


def example(r):
    """Locally produce exactly the rows of the Walnut shift example."""
    # In breadth-first order a state has either one or two distinct successors.
    # A 1 produces a new 10, a 0 a new 1. The block lengths are Fibonacci.
    small, flags = np.array([1], dtype=np.uint8), np.array([1, 0], dtype=np.uint8)
    for _ in range(r):
        small, flags = flags, np.concatenate((flags, small))
    i = np.arange(len(flags))
    j = i % len(small)
    zero = j + (np.cumsum(small, dtype=np.int64) - small)[j]
    return zero, zero + small[j], i < len(small)


def exported(path):
    """Read the complete one-track table without changing row numbers."""
    zero, one, accept = [], [], []
    with path.open('rb') as src:
        lines = (line.split() for line in src if line.strip())
        if next(lines, []) != [b'msd_2']:
            raise ValueError('expected a one-track msd_2 answer')
        for state, flag in lines:
            if int(state) != len(zero) or flag not in (b'0', b'1'):
                raise ValueError('expected contiguous states with Boolean output')
            for digit, col in [(b'0', zero), (b'1', one)]:
                x, arrow, target = next(lines, (None, None, None))
                if x != digit or arrow != b'->' or not target.isdigit():
                    raise ValueError('expected two ordered edges for each state')
                col.append(int(target))
            accept.append(flag == b'1')
    return np.asarray(zero), np.asarray(one), np.asarray(accept)


def reverse(a, cols, final, budget):
    """Exact preimages, starting at the empty suffix. No forward product."""
    def small(values):
        return sum(int(b) << i for i, b in enumerate(values))

    def key(x, y):
        return x, np.packbits(y, bitorder='little').tobytes()

    nodes = [key(small(a.final), final)]
    index = {nodes[0]: 0}
    edges = []
    via = [None]
    for i, (xs, ys) in enumerate(nodes):
        bits = np.unpackbits(np.frombuffer(ys, dtype=np.uint8), bitorder='little')
        for b, col in enumerate(cols):
            x = small(((xs >> r[2*b]) | (xs >> r[2*b+1])) & 1 for r in a.rows)
            pair = key(x, bits[col])
            if pair not in index:
                if len(nodes) >= budget:
                    raise ValueError(f'more than {budget} reverse nodes. Try a different plan.')
                index[pair] = len(nodes)
                via.append((i, b))
                nodes.append(pair)
            edges.append(index[pair])
    return nodes, edges, via


def program(ops):
    return '[' + ',\n  '.join(f'.{kind} {d} ({literal(mask)})'
                            for kind, d, mask in ops) + ']'


def data(table, routes):
    zero, one, accept = table
    low, high = routes
    second = ('low ++ ' + program(high[len(low):]) if low and high[:len(low)] == low
              else program(high))
    return f"""def rows : Data where
  size := {len(zero)}
  zero := [
    {planes(zero)}]
  one := [
    {planes(one)}]
  final := {literal(packed(accept))}

def low : Route := {program(low)}

def high : Route := {second}

theorem digit0 : check rows.size low rows.zero = true := by decide +kernel
theorem digit1 : check rows.size high rows.one = true := by decide +kernel"""


def witness(a, name, graph, paths):
    # Describe each large set by a path to it. All edges are checked,
    # including those outside this spanning tree. Avoid duplicate literals.
    nodes, edges, via = graph
    masks, labels = [], []
    for i, ((xs, _), step) in enumerate(zip(nodes, via)):
        if step is None:
            expr = 'rows.final'
        else:
            j, b = step
            expr = f'preimage rows.size {["low", "high"][b]} mask{j}'
        masks.append(f'def mask{i} : Nat := {expr}')
        labels.append(f'({xs}, mask{i})')
    return '\n'.join(masks) + f"""

def witness : Graph where
  size := {len(nodes)}
  label i := [{', '.join(labels)}][i]?.getD (0, 0)
  edge := Packed.step {render.packed(edges)} 1

theorem covers : projection Small.{name} {len(a.rows)} rows low high witness
    {render.paths(paths)} = true := by decide +kernel"""


def optimal(r, n, name):
    return f"""open Examples.ThueMorse Examples.StateBound

theorem recognizes : rows.machine.Recognizes (fun v => P {r} (v 0)) := by
  have eq : IsParity Small.wordT := by decide +kernel
  intro w
  refine (query_spec w).trans ?_
  change (∃ a, a = {1<<r} ∧ Small.wordT.get (values w 0) ≠
    Small.wordT.get (values w 0 + a)) ↔ P {r} (values w 0)
  simp only [ne_eq, same_letter eq, exists_eq_left, P]

theorem necessary {{Q : Type}} {{A : Machine 1 Q}}
    (h : A.Recognizes (fun v => P {r} (v 0))) :
    ∃ f : Fin {n} → Q, (∀ i j, f i = f j → i = j) ∧
    ∀ i, ∃ w, A.run w = f i := by
  have bound := lower_bound {r} h
  rwa [show count ({r}+1) = {n} by decide +kernel] at bound

theorem minimum_graph : witness.size = {r+5} ∧
    ∀ {{m d p q g paths}}, projection Small.{name} m d p q g paths = true →
      witness.size ≤ g.size := by
  have eq : IsParity Small.wordT := by decide +kernel
  have spec : Small.{name}.Recognizes (fun v => Examples.BulkMinimum.source {r} (v 0) (v 1)) := by
    intro w
    refine (Small.query_spec w).trans ?_
    simp only [ne_eq, same_letter eq, Examples.BulkMinimum.source, P]
    exact and_congr_right fun h => by rw [h]
  exact ⟨rfl, fun ok => Examples.BulkMinimum.lower spec ok⟩

#check necessary recognizes
#print axioms recognizes
#print axioms necessary
#print axioms minimum_graph"""


def proof(plan, seqs, table, ns, *, r=None, general=False, budget=1024, damage=None):
    if len(plan.root.order) != 2:
        raise ValueError('a source with exactly two free variables is required')
    z, o, final = table
    routes = programs(z, o, general)
    a = plan.root.machine
    graph = reverse(a, (z, o), final, budget)
    paths = list(padding(a).values())
    # Negative controls are applied *after* computing the certificates.
    if damage == 'row':
        o = o.copy()
        o[-1] ^= 1
    if damage == 'route':
        kind, d, m = routes[0][0]
        routes[0][0] = kind, d, m ^ 1
    if damage == 'output':
        final = final.copy()
        final[-1] = not final[-1]
    if damage == 'edge':
        graph[1][0] = 0
    if damage == 'padding':
        paths = [[]]
    header = 'import WalnutLean.MaskLiteral\nimport WalnutLean.BulkProjection\n'
    if r is not None:
        header += 'import Examples.BulkMinimum\nimport Examples.ThueMorse\n'
    src = header + plan.lean(ns+'.Small', seqs, strategy='auto')
    hide, visible = plan.root.order
    v = lean_name(hide)
    public = plan.original.pretty({hide: v, visible: 'v_ 0'},
                                  {name: 'Small.word'+name for name in seqs})
    return src + f"""
namespace {ns}
open WalnutLean WalnutLean.Bulk

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

{data((z, o, final), routes)}

{witness(a, plan.root.name, graph, paths)}

theorem query_spec : rows.machine.Recognizes (fun v_ =>
    ∃ {v} : Nat, {public}) := by
  have e := project Small.{plan.root.name}_spec (by decide +kernel) digit0 digit1 covers
  intro w
  have h := e w
  simp only [extend_zero, show (1 : Fin 2) = (0 : Fin 1).succ from rfl, extend_succ] at h
  walnut_query h

theorem upper (w : Word 1) : rows.machine.run w < {len(z)} :=
  bounded (by decide +kernel) digit0 digit1 w

#print axioms query_spec
#print axioms upper

{optimal(r, len(z), plan.root.name) if r is not None else ''}
end {ns}
"""


def standalone(src):
    imports, body = src.split('\n\n', 1)
    all_modules = [s.removeprefix('import ') for s in imports.splitlines()]
    return bundle(all_modules, 'import Std\nimport Lean.Elab.Term') + '\n' + body


def small(home, text, hide, words):
    plan = Plan(text, carry=True)
    if len(plan.root.order) != 2 or hide not in plan.root.order:
        raise ValueError('the variable to hide must be one of two free variables')
    if plan.root.order[0] != hide:
        dest = (hide, plan.root.order[0])
        plan.nodes.clear()
        plan.root = plan.insert(plan.normal, dest)
    plan.run(home, words)
    return plan


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    which = parser.add_mutually_exclusive_group(required=True)
    which.add_argument('--shift', type=int, help='Thue–Morse shift exponent, from 1 to 30')
    which.add_argument('--source', help='a Walnut predicate with exactly two free variables')
    parser.add_argument('--hide', help='existentially quantify this variable in --source')
    parser.add_argument('--walnut', type=Path, required=True)
    parser.add_argument('--word', action='append', default=[], metavar='NAME[=PATH]')
    parser.add_argument('--namespace')
    parser.add_argument('--general', action='store_true', help='force general column routing')
    parser.add_argument('--standalone', action='store_true')
    parser.add_argument('--max-nodes', type=int, default=1024, help='stop an expensive reversal')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--table', type=Path, help='complete one-track Walnut .txt answer')
    group.add_argument('--local', action='store_true', help='construct the shift table locally')
    parser.add_argument('--output', '-o', type=Path)
    args = parser.parse_args()
    try:
        r = args.shift
        if r is not None:
            if not 1 <= r <= 30 or args.hide or args.word:
                parser.error('use --shift 1..30 without --word or --hide')
            text, hide = f'a={1<<r} & T[x]!=T[x+a]', 'a'
            args.word = ['T']
        else:
            if not args.hide or args.local:
                parser.error('--source requires --hide and is incompatible with --local')
            text, hide = args.source, args.hide
        seqs = {}
        for spec in args.word:
            name, sep, filename = spec.partition('=')
            if name in seqs or not re.fullmatch(r'[A-Z][A-Za-z0-9]*', name):
                parser.error(f'bad or duplicate sequence name {name!r}')
            path = Path(filename) if sep else args.walnut/'Word Automata Library'/(name+'.txt')
            seqs[name] = Sequence.load(path)
        plan = small(args.walnut, text, hide, seqs)
        if args.table:
            table = exported(args.table)
        elif args.local:
            table = example(r)
        else:
            query = f'E{hide} ({text})'
            results, _ = walnut.run(args.walnut, {'answer': (query, plan.root.order[1:])},
                                    {k: v.path for k, v in seqs.items()}, strategy='Brz')
            b = results['answer']
            table = (*np.asarray(b.rows).T, np.asarray(b.final))
        ns = args.namespace or (f'Examples.Bulk{r}' if r else 'Demo')
        src = proof(plan, seqs, table, ns, r=r, general=args.general, budget=args.max_nodes)
        if args.standalone:
            src = standalone(src)
        if args.output:
            args.output.write_text(src)
        else:
            sys.stdout.write(src)
    except (OSError, ValueError, RuntimeError) as e:
        parser.error(str(e))


if __name__ == '__main__':
    main()

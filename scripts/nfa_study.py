#!/usr/bin/env python3
"""Generate Lean certificates for every two-letter NFA in the pinned corpus."""

from __future__ import annotations

import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import re

import numpy as np

from bulk import data, program, standalone
from bundle import ROOT
from intermediates import PIN
from walnutlean.columns import literal, packed, planes, route
from walnutlean.render import packed as indices


def binary(raw, n):
    """Parse the BA data separately from the counting experiment."""
    start, *rest = raw.decode('ascii').splitlines()
    start = int(start)
    if not 0 <= start < n:
        raise ValueError('initial state out of range')
    rows = [[[] for _ in range(n)] for _ in range(2)]
    end = False
    final = 0
    for line in rest:
        if line.isdecimal() and int(line) < n:
            end = True
            final |= 1 << int(line)
        else:
            m = re.fullmatch(r'([01]),([0-9]+)->([0-9]+)', line)
            if end or not m or max(int(m[2]), int(m[3])) >= n:
                raise ValueError(f'bad binary BA record {line!r}')
            rows[int(m[1])][int(m[2])].append(int(m[3]))
    return start, final, rows


def bits(values):
    return sum(1 << i for i, x in enumerate(values) if x)


def reverse(seed, cols, cap):
    """Enumerate exact preimages. Paths spell reversed distinguishing words."""
    states = [seed]
    paths = [()]
    index = {seed: 0}
    edges = []
    for i, x in enumerate(states):
        accept = x.to_bytes((len(cols[0])+7)//8, 'little')
        for a, col in enumerate(cols):
            y = bits(any(accept[j//8] & (1 << (j%8)) for j in row) for row in col)
            if y not in index:
                if len(states) >= cap:
                    raise ValueError(f'more than {cap} subsets')
                index[y] = len(states)
                states.append(y)
                paths.append(paths[i]+(a,))
            edges.append(index[y])
    return states, paths, edges


def construct(start, final, rows, cap):
    # Reverse twice. Keep both the first graph and words reaching its nodes.
    sets, paths, edges = reverse(final, rows, cap)
    init = bits((s >> start) & 1 for s in sets)
    cols = [[(i,) for i in edges[a::2]] for a in (0, 1)]
    states, prefixes, answer = reverse(init, cols, cap)
    dual = [bits((s >> j) & 1 for s in states) for j in range(len(sets))]
    dfa = (np.asarray(answer[::2]), np.asarray(answer[1::2]),
           np.asarray([s & 1 for s in states]))
    # The lowest differing bit supplies one distinguishing suffix per pair.
    tests = set()
    for i, x in enumerate(states):
        for y in states[:i]:
            diff = x ^ y
            tests.add((diff & -diff).bit_length()-1)
    suffixes = [paths[j][::-1] for j in sorted(tests)]
    return dfa, (sets, dual, edges), prefixes, suffixes


def columns(rows):
    """The kth target at each state, with absent entries masked out."""
    for k in range(max(map(len, rows))):
        dom = np.array([len(r) > k for r in rows])
        dest = np.array([r[k] if len(r) > k else 0 for r in rows])
        yield dom, dest


def vector(xs):
    return '[' + ', '.join(map(str, xs)) + ']'


def masks(xs, width):
    z = sum(x << (width*i) for i, x in enumerate(xs))
    return f'⟨{width}, {literal(z)}⟩'


def proof(ns, n, start, final, rows, cap=1024):
    table, (sets, dual, edges), prefixes, suffixes = construct(start, final, rows, cap)
    m = len(prefixes)
    slots = [list(columns(c)) for c in rows]
    cols = [vector(f'⟨{literal(packed(b))}, [{planes(z)}]⟩' for b, z in block) for block in slots]
    routes = [vector(program(route(z)) for _, z in block) for block in slots]
    src = f"""namespace {ns}
open WalnutLean WalnutLean.Bulk

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def input : NFA where
  size := {n}
  start := {start}
  zero := {cols[0]}
  one := {cols[1]}
  final := {literal(final)}

def routes : NFA.Routes where
  zero := {routes[0]}
  one := {routes[1]}

theorem valid : input.applies routes = true := by decide +kernel

{data(table, tuple(route(c) for c in table[:2]))}

def witness : Cover 1 (Nat × Nat) :=
  pairCover 1 {len(sets)}
    {masks(sets, n)}
    {masks(dual, m)}
    {indices(edges)}

theorem covers : input.certifies routes rows low high witness = true := by decide +kernel

theorem equivalent (w : Word 1) : input.accepts w ↔ rows.machine.accepts w :=
  NFA.equivalent valid (by decide +kernel) digit0 digit1 covers w

theorem upper (w : Word 1) : rows.machine.run w < {m} :=
  bounded (by decide +kernel) digit0 digit1 w

def prefixes (i : Nat) : Word 1 := {vector(map(vector, prefixes))}[i]?.getD []
def suffixes : List (Word 1) := {vector(map(vector, suffixes))}

theorem distinct : NFA.separates rows.machine {m} prefixes suffixes = true :=
  by decide +kernel

theorem necessary {{Q : Type}} {{D : Machine 1 Q}} (h : ∀ w, input.accepts w ↔ D.accepts w) :
    ∃ f : Fin {m} → Q, (∀ i j, f i = f j → i = j) ∧
      ∀ i, ∃ w, D.run w = f i :=
  NFA.necessary equivalent distinct h

#print axioms equivalent
#print axioms upper
#print axioms necessary
end {ns}
"""
    meta = dict(states=n, edges=sum(len(r) for c in rows for r in c),
                slots=list(map(len, slots)), reverse=len(sets), dfa=m,
                tests=len(suffixes))
    return src, meta


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('repo', type=Path, help='checkout of jn1z/OTF_benchmarks at '+PIN)
    p.add_argument('-o', '--output', type=Path, default=ROOT/'build'/'nfa')
    p.add_argument('--standalone', action='store_true')
    args = p.parse_args()
    args.output.mkdir(exist_ok=True, parents=True)
    with (ROOT/'benchmarks/intermediates.csv').open() as src:
        records = [r for r in csv.DictReader(src) if int(r['symbols']) == 2]
    imports = 'import WalnutLean.MaskLiteral\nimport WalnutLean.NFA\n\n'
    notice = (args.repo/'LICENSE.txt').read_text().strip()
    for r in records:
        name = r['name']
        path = 'systems/walnut/'+name+'.ba'
        raw = (args.repo/path).read_bytes()
        digest = sha256(raw).hexdigest()
        if digest != r['sha256']:
            raise ValueError('unexpected input data for '+name)
        n = int(r['states'])
        body, meta = proof('Binary.'+name, n, *binary(raw, n))
        expect = dict(edges='edges', reverse='reverse', dfa='published_answer_min')
        for k, field in expect.items():
            if meta[k] != int(r[field]):
                raise ValueError(f'check {k} count for {name}')
        ref = f'https://github.com/jn1z/OTF_benchmarks/blob/{PIN}/{path}'
        source = imports + f'-- Input data from {ref}\n-- SHA-256 {digest}\n' + (
            '\n'.join('-- '+line if line else '--' for line in notice.splitlines()) + '\n\n'+body)
        if args.standalone:
            source = standalone(source)
        result = args.output/(name+'.lean')
        result.write_text(source)
        print(json.dumps(dict(name=name, **meta, bytes=result.stat().st_size,
                              sha256=sha256(result.read_bytes()).hexdigest())), flush=True)


if __name__ == '__main__':
    main()

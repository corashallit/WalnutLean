#!/usr/bin/env python3
"""Rebuild all completed union bases with a second implementation.

Compute the forward DFA from the basis equations alone. No minimizer or
target size is supplied to the construction. The published counts are used
for a comparison after each traversal.
"""

from __future__ import annotations

from argparse import ArgumentParser
import csv
from hashlib import sha256
import json
from pathlib import Path

import numpy as np

from bundle import ROOT
from intermediates import parse
from walnutlean.columns import packed


def join(basis, x):
    """Indices witnessing a union, or None to retain the new set."""
    y = 0
    if x == 0:
        return 0
    select = 0
    for i, b in enumerate(basis):
        if b & x == b and b | y != y:
            y |= b
            select |= 1 << i
            if x == y:
                return select
    return None


def build(final, cols, limit=1024):
    """Root = empty suffix. Each new set prepends one letter to an older suffix."""
    n = len(final)
    basis = [packed(final)]
    parent = [None]
    codes = {basis[0]: 1}
    terms = [[] for _ in cols]
    for i, x in enumerate(basis):
        buf = np.frombuffer(x.to_bytes((n+7)//8, 'little'), dtype=np.uint8)
        xs = np.unpackbits(buf, count=n, bitorder='little').view(bool)
        for a, (src, dst) in enumerate(cols):
            pred = np.zeros(n, dtype=bool)
            pred[src[xs[dst]]] = True
            y = packed(pred)
            if y not in codes:
                choice = join(basis, y)
                if choice is None:
                    if len(basis) >= limit:
                        raise ValueError('basis size exceeds fixed budget')
                    choice = 1 << len(basis)
                    basis.append(y)
                    parent.append((i, a))
                codes[y] = choice
            terms[a].append(codes[y])
    return basis, parent, terms


def deterministic(start, basis, terms):
    """State after u records which basis sets contain an endpoint of u."""
    s = sum(((x >> start) & 1) << i for i, x in enumerate(basis))
    states = [s]
    seen = {s: 0}
    edges = []
    for x in states:
        row = []
        for col in terms:
            y = sum(1 << i for i, choice in enumerate(col) if x & choice)
            if y not in seen:
                seen[y] = len(states)
                states.append(y)
            row.append(seen[y])
        edges.append(row)
    return states, edges


def product(info, raw):
    n, k = int(info['states']), int(info['symbols'])
    init, final, cols = parse(raw, n, k)
    start = int(init.argmax())
    basis, parent, terms = build(final, cols, int(info['limit']))
    states, edges = deterministic(start, basis, terms)
    return (start, final, cols), (basis, parent, terms), (states, edges)


def table_hash(states, edges):
    # Output bits, then rows in BFS order with the input letters sorted.
    return sha256(json.dumps(([x & 1 for x in states], edges),
                             separators=(',', ':')).encode()).hexdigest()


def cases(repo):
    with (ROOT/'benchmarks/intermediates.csv').open() as f:
        inputs = {r['name']: r for r in csv.DictReader(f)}
    with (ROOT/'benchmarks/unions.csv').open() as f:
        rows = list(csv.DictReader(f))
    if list(inputs) != [r['name'] for r in rows]:
        raise ValueError('the two input manifests differ')
    for row in rows:
        name = row['name']
        info = inputs[name]
        if any((info[k] or '0') != row[k] for k in row.keys() & info.keys()):
            raise ValueError('exact graph counts disagree for '+name)
        if int(row['basis_cut']):
            continue
        raw = (repo/'systems/walnut'/(name+'.ba')).read_bytes()
        if sha256(raw).hexdigest() != info['sha256']:
            raise ValueError('unexpected input data for '+name)
        yield info, row, raw


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('repo', type=Path, help='checkout of jn1z/OTF_benchmarks')
    args = p.parse_args()
    for info, row, raw in cases(args.repo):
        _, (basis, parent, terms), (states, edges) = product(info, raw)
        widths = [x.bit_count() for col in terms for x in col]
        counts = dict(basis=len(basis), processed=len(widths), joins=sum(x > 1 for x in widths),
                      refs=sum(widths), widest=max(widths))
        if any(int(row[k]) != v for k, v in counts.items()):
            raise ValueError('witness counts disagree for '+row['name'])
        depths = [0]
        for i, a in parent[1:]:
            depths.append(depths[i]+1)
        print(json.dumps(dict(name=row['name'], **counts, max_length=max(depths),
                              dfa=len(states), transitions=sum(map(len, edges)),
                              accepting=sum(x & 1 for x in states),
                              published=int(info['published_answer_min']),
                              sha256=table_hash(states, edges))), flush=True)


if __name__ == '__main__':
    main()

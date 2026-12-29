#!/usr/bin/env python3
"""Measure exact set graphs on Nicol and Frohme's Walnut NFA inputs.

Only read data (BA and CSV). No external code or Walnut commands are run.
Each pass stops as soon as it has a rigorous lower bound above its cap.
"""

from __future__ import annotations

import argparse
from collections import deque
import csv
from hashlib import sha256
from pathlib import Path
import sys

import numpy as np

PIN = '801379b4dbebcca7e52acfec4389f7f16e059dc2'
PUBLISHED = 'data/walnut-2025-12-24-16-19-42/brz-otf.csv'
DIGEST = 'dffda3b1031322423a621af4093b41afa6314622e1fa3d333cd666131a48084a'


def parse(raw, n, k):
    """One initial state, integer symbol,from->to edges, then final states."""
    start, _, rest = raw.partition(b'\n')
    stop = rest.index(b'\n', rest.rindex(b'->'))
    edges, finals = rest[:stop], rest[stop:].split()
    if not finals or edges.count(b',') != edges.count(b'->'):
        raise ValueError('unexpected BA delimiters')
    a = np.fromstring(edges.replace(b'->', b' ').replace(b',', b' '), dtype=np.int32,
                      sep=' ').reshape(-1, 3)
    if len(a) != edges.count(b'\n')+1 or a.min() < 0 or a[:, 1:].max() >= n:
        raise ValueError('invalid BA edges')
    if np.unique(a[:, 1:]).size != n:
        raise ValueError('unexpected state numbering')
    # Compact by letter, preserving the source/target pairs and all duplicates.
    labels = a[:, 0]
    order = np.argsort(labels, kind='stable')
    cuts = np.flatnonzero(np.diff(labels[order]))+1
    columns = np.split(a[order, 1:], cuts)
    if len(columns) != k:
        raise ValueError('alphabet size mismatch')
    init, accept = np.zeros(n, dtype=bool), np.zeros(n, dtype=bool)
    init[int(start)] = True
    accept[list(map(int, finals))] = True
    return init, accept, [(a[:, 0].copy(), a[:, 1].copy()) for a in columns]


def explore(seed, columns, limit):
    """Reachable distinct sets, including the empty set when reachable."""
    def key(bits):
        return np.packbits(bits, bitorder='little').tobytes()

    root = key(seed)
    seen = {root}
    todo = deque([(root, 0)])
    y = np.zeros_like(seed)
    while todo:
        packed, depth = todo.popleft()
        x = np.unpackbits(np.frombuffer(packed, dtype=np.uint8), count=len(seed),
                          bitorder='little').view(bool)
        for a, b in columns:
            y.fill(False)
            y[b[x[a]]] = True
            token = key(y)
            if token not in seen:
                seen.add(token)
                if len(seen) > limit:
                    return len(seen), depth+1
                todo.append((token, depth+1))
    return len(seen), None


def records(repo, limit):
    path = repo/PUBLISHED
    if sha256(path.read_bytes()).hexdigest() != DIGEST:
        raise ValueError(f'expected jn1z/OTF_benchmarks at {PIN}')
    published = {r['name']: r for r in csv.DictReader(path.read_text().splitlines())}
    inputs = sorted((repo/'systems/walnut').glob('*.ba'))
    if len(inputs) != 52 or set(published) != {x.name for x in inputs}:
        raise ValueError('expected the 52 inputs of the dated results')
    for src in inputs:
        info = published[src.name]
        n, k = int(info['size']), int(info['inputs'])
        data = src.read_bytes()
        init, accept, edges = parse(data, n, k)
        f, fd = explore(init, edges, limit)
        r, rd = explore(accept, [(b, a) for a, b in edges], limit)
        yield dict(name=src.stem, states=n, symbols=k, edges=sum(len(a) for a, _ in edges),
                   initial=int(init.argmax()), accepting=int(accept.sum()), limit=limit,
                   forward=f, forward_cut=fd, reverse=r, reverse_cut=rd,
                   published_reverse_min=info['size_sc1_min'],
                   published_answer_min=info['size_sc2_min'], sha256=sha256(data).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repo', type=Path, help='checkout of jn1z/OTF_benchmarks at '+PIN)
    parser.add_argument('--limit', type=int, default=1024)
    args = parser.parse_args()
    if args.limit < 1:
        parser.error('use a positive limit')
    for i, row in enumerate(records(args.repo, args.limit)):
        if not i:
            writer = csv.DictWriter(sys.stdout, row.keys(), lineterminator='\n')
            writer.writeheader()
        writer.writerow(row)
        sys.stdout.flush()


if __name__ == '__main__':
    main()

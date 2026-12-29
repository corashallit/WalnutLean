"""Untrusted witnesses. All relations returned here must pass the Lean checker."""

from __future__ import annotations

import re
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Callable, NamedTuple


@dataclass(frozen=True)
class DFA:
    arity: int
    rows: tuple[tuple[int, ...], ...]
    final: tuple[bool, ...]

    @property
    def alphabet(self):
        return range(1 << self.arity)

    def step(self, state, col):
        return self.rows[state][col]

    def run(self, word):
        q = 0
        for col in word:
            q = self.rows[q][col]
        return self.final[q]

    @classmethod
    def constant(cls, arity, b):
        return cls(arity, ((0,) * (1 << arity),), (b,))

    @classmethod
    def load(cls, directory: Path, name: str, order: tuple[str, ...]):
        """Walnut .txt numbers states from 0. The .gv specifies the track order."""
        lines = [s.strip() for s in (directory / (name + '.txt')).read_text().splitlines()
                 if s.strip() and not s.startswith('#')]
        if not lines:
            raise ValueError(f'{name}: empty automaton file')
        if lines in (['true'], ['false']):
            return cls.constant(len(order), lines == ['true'])
        gv = (directory / (name + '.gv')).read_text()
        labels = re.search(r'(?m)^label\s*=\s*"\(([^)]*)\):', gv)
        if labels is None:
            raise ValueError(f'{name}: missing ordered track names')
        tracks = tuple(t.strip() for t in labels[1].split(',') if t.strip())
        if sorted(tracks) != sorted(order) or lines[0].split() != ['msd_2'] * len(order):
            raise ValueError(f'{name}: expected msd_2 tracks {order}, got {tracks}: {lines[0]}')
        rows, final = [], []
        for line in lines[1:]:
            if '->' in line:
                bits, target = line.split('->')
                bits = bits.split()
                if len(bits) != len(order) or any(b not in ('0', '1') for b in bits):
                    raise ValueError(f'{name}: bad column {line}')
                col = sum(int(b) << order.index(t) for t, b in zip(tracks, bits))
                if not rows:
                    raise ValueError(f'{name}: transition before first state')
                if rows[-1][col] is not None:
                    raise ValueError(f'{name}: multiple transitions at {col}')
                rows[-1][col] = int(target)
            else:
                s, out = map(int, line.split())
                if s != len(rows) or out not in (0, 1):
                    raise ValueError(f'{name}: unexpected state {line}')
                rows.append([None] * (1 << len(order)))
                final.append(bool(out))
        if not rows:
            raise ValueError(f'{name}: no start state')
        if any(x is not None and x not in range(len(rows)) for row in rows for x in row):
            raise ValueError(f'{name}: transition outside state set')
        # Missing edges in a Walnut acceptor mean rejection.
        if not any(final):
            return cls.constant(len(order), False)
        sink = len(rows)
        if any(None in row for row in rows):
            rows.append([sink] * (1 << len(order)))
            final.append(False)
        else:
            if all(final):
                return cls.constant(len(order), True)
        result = tuple(tuple(sink if x is None else x for x in row) for row in rows)
        return cls(len(order), result, tuple(final))


class Graph(NamedTuple):
    nodes: list
    edges: list[list[int]]


def cover(arity: int, root, step: Callable) -> Graph:
    """Reachable pairs. Labels, numbering and transitions are checked by Lean."""
    nodes, index, edges = [root], {root: 0}, []
    for node in nodes:
        row = []
        for col in range(1 << arity):
            nxt = step(node, col)
            if nxt not in index:
                index[nxt] = len(nodes)
                nodes.append(nxt)
            row.append(index[nxt])
        edges.append(row)
    return Graph(nodes, edges)


def forward(a: DFA, b: DFA) -> Graph:
    return cover(a.arity, (0, 0),
                 lambda st, c: (a.step(st[0], c), b.step(st[1], c >> 1)))


class SubsetIndex:
    """Index each set under one member. A superset must contain that member.

    Use the smallest bucket for new sets. Search all eligible buckets in a
    lookup, returning the earliest insertion to preserve the traversal order.
    The empty set has a dedicated bucket that is always eligible.
    """

    def __init__(self):
        self.keys = {}
        self.buckets = defaultdict(dict)
        self.serial = 0

    def __contains__(self, subset):
        return subset in self.keys

    def add(self, subset, value):
        if subset in self:
            return
        key = min(subset, key=lambda q: len(self.buckets[q]), default=None)
        self.keys[subset] = key
        self.buckets[key][subset] = (self.serial, value)
        self.serial += 1

    def remove_supersets(self, s):
        for t in [old for old in self.keys if s < old]:
            del self.buckets[self.keys.pop(t)][t]

    def first(self, s):
        limit, found = self.serial, None
        for key in (None, *s):
            for t, (rank, value) in self.buckets.get(key, {}).items():
                if rank >= limit:
                    break
                if t <= s:
                    limit, found = rank, value
                    break
        return found

    def witness(self, s):
        hit = self.first(s)
        if hit is None:
            raise ValueError('no supporting set of hidden states')
        return hit


def backward(a: DFA, b: DFA) -> tuple[Graph, list[tuple[int, ...]]]:
    """Prove B is contained in the projection of A by covering reachable subsets.

    State (q, S) records a visible state q together with a lower bound S on
    states reachable in A. A smaller S at the same q is a stronger invariant
    for the rest of the run. Only minimal sets are needed.
    """
    # On the hidden track the witness may have arbitrarily many extra digits.
    paths, states = {0: ()}, [0]
    for q in states:
        for h in (0, 1):
            s = a.step(q, h)
            if s not in paths:
                paths[s] = paths[q] + (h,)
                states.append(s)

    def image(subset, col):
        return frozenset(a.step(s, 2 * col + h) for s in subset for h in (0, 1))

    root = frozenset(states)
    minima = defaultdict(SubsetIndex)
    minima[0].add(root, root)
    todo = [(0, root)]
    for q, subset in todo:
        if subset not in minima[q]:
            continue
        if b.final[q] and not any(a.final[r] for r in subset):
            raise ValueError('could not justify a projected accepting state')
        for col in b.alphabet:
            u = b.step(q, col)
            t = image(subset, col)
            known = minima[u]
            if known.first(t) is not None:
                continue
            known.remove_supersets(t)
            known.add(t, t)
            todo.append((u, t))

    def step(st, c):
        q, subset = st
        u = b.step(q, c)
        return u, minima[u].witness(image(subset, c))

    initial = minima[0].witness(root)
    graph = cover(b.arity, (0, initial), step)
    # Only a subset of the states in each label is needed for a lift.
    # Several passes can remove redundant paths after merging nodes.
    for _ in range(8):
        smaller = trim(a, b, graph)
        if cost(smaller) >= cost(graph):
            break
        graph = smaller
    return graph, [paths[q] for q in sorted(graph.nodes[0][1])]


def cost(g: Graph):
    return len(g.nodes), sum(len(s) for _, s in g.nodes)


def trim(a: DFA, b: DFA, graph: Graph) -> Graph:
    """Propagate only required witnesses backwards along incoming edges.

    Start with one accepting state at each positive node. Every requirement
    needs one preimage on each incoming edge. After saturation, merge nodes
    when the smaller label is already supported by all incoming edges.
    """
    need = [set() for _ in graph.nodes]
    pred = [[] for _ in graph.nodes]
    todo = []
    for i, ((q, available), row) in enumerate(zip(graph.nodes, graph.edges)):
        if b.final[q]:
            target = min(x for x in available if a.final[x])
            todo.append((i, target))
            need[i].add(target)
        for col, j in enumerate(row):
            pred[j].append((i, col))

    preimage = [defaultdict(set) for _ in b.alphabet]
    for state, row in enumerate(a.rows):
        for digit, target in enumerate(row):
            preimage[digit >> 1][target].add(state)
    for i, target in todo:
        for j, col in pred[i]:
            candidates = preimage[col][target]
            if not candidates.isdisjoint(need[j]):
                continue
            y = min(graph.nodes[j][1] & candidates)
            need[j].add(y)
            todo.append((j, y))

    nodes = [(s[0], frozenset(t)) for s, t in zip(graph.nodes, need)]
    index = defaultdict(dict)
    for i, (q, s) in enumerate(nodes):
        index[q].setdefault(s, i)
    options = defaultdict(SubsetIndex)
    for q, labels in index.items():
        for s, i in sorted(labels.items(), key=lambda p: len(p[0])):
            options[q].add(s, i)

    def step(i, c):
        q, _ = nodes[graph.edges[i][c]]
        image = frozenset(a.rows[x][2*c+h] for x in need[i] for h in range(2))
        return options[q].witness(image)

    root = options[0].witness(nodes[0][1])
    g = cover(b.arity, root, step)
    return Graph([nodes[i] for i in g.nodes], g.edges)

#!/usr/bin/env python3
"""Cross-check both traversals on every two-state binary NFA, then damage proofs."""

from collections import deque
from itertools import product
from pathlib import Path
import subprocess
import tempfile
import unittest

import numpy as np

from basis_study import build, deterministic, table_hash
from bundle import ROOT
from intermediates import explore, parse
from nfa_study import binary, columns, construct, proof
import union_trials


class Small(unittest.TestCase):
    def test_ba(self):
        raw = b'1\n0,0->0\n1,0->1\n0,1->0\n0,1->0\n0,1->1\n1\n'
        start, final, rows = binary(raw, 2)
        self.assertEqual((start, final, rows), (1, 2, [[[0], [0, 0, 1]], [[1], []]]))
        for col in rows:
            restored = [[] for _ in col]
            for dom, dest in columns(col):
                for i, (yes, j) in enumerate(zip(dom, dest)):
                    if yes:
                        restored[i].append(j)
            self.assertEqual(restored, col)
        init, accept, cols = parse(raw, 2, 2)
        self.assertEqual(explore(init, cols, 8), (3, None))
        self.assertEqual(explore(accept, [(b, a) for a, b in cols], 1), (2, 1))
        with self.assertRaises(ValueError):
            binary(raw.replace(b'0,0', b'2,0'), 2)
        with self.assertRaises(ValueError):
            parse(raw, 2, 3)

    def test_all(self):
        # Up to renaming, state 0 can always be chosen as the initial state.
        for masks in product(range(4), repeat=4):
            rows = [[[j for j in range(2) if masks[2*a+i] & 1 << j]
                     for i in range(2)] for a in range(2)]
            cols = []
            for col in rows:
                base = [(i, j) for i, js in enumerate(col) for j in js]
                cols.append(tuple(np.asarray(base, dtype=int).reshape(-1, 2).T))
            for f in range(4):
                final = np.asarray([bool(f & 1 << i) for i in range(2)])
                basis, _, terms = build(final, cols)
                states, edges = deterministic(0, basis, terms)
                (z, o, end), graph, _, _ = construct(0, f, rows, 16)
                self.assertLessEqual(len(basis), len(graph[0]))
                self.assertEqual(table_hash(states, edges),
                                 table_hash(end.tolist(), np.asarray([z, o]).T.tolist()))
                # Independently explore the full forward product, including sinks.
                queue = deque([((0,), 0)])
                seen = set()
                while queue:
                    active, i = queue.popleft()
                    if (active, i) in seen:
                        continue
                    seen.add((active, i))
                    self.assertEqual(any(final[q] for q in active), bool(states[i] & 1))
                    for a, col in enumerate(rows):
                        nxt = tuple(sorted({j for q in active for j in col[q]}))
                        queue.append((nxt, edges[i][a]))


class Kernel(unittest.TestCase):
    def test_union(self):
        # Three symbols, a missing transition and a nondeterministic one.
        # One preimage is genuinely the union of two distinct earlier sets.
        cols = [(np.array(a), np.array(b)) for a, b in [
            ([0, 1], [1, 3]), ([0, 2, 3], [2, 2, 0]), ([0, 0], [1, 3])]]
        source = (0, np.array([False, True, True, True]), cols)
        cert = build(*source[1:])
        answer = deterministic(0, cert[0], cert[2])
        self.assertTrue(any(x.bit_count() > 1 for col in cert[2] for x in col))
        src = union_trials.proof('Test', source, cert, answer)
        header = 'import WalnutLean.MaskLiteral\nimport WalnutLean.UnionCheck\n\n'
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'Check.lean'
            for old, new in [('', ''), ('mask% "140"', 'mask% "40"'),
                             ('start := ⟨0,', 'start := ⟨2,'),
                             ('final := mask% "1e"', 'final := mask% "1f"')]:
                with self.subTest(old=old):
                    self.assertIn(old, src)
                    path.write_text(header+src.replace(old, new, 1))
                    result = union_trials.check(path, 120, 3000)
                    if old:
                        self.assertEqual(result['status'], 'error')
                        self.assertIn('is false', path.with_suffix('.log').read_text())
                    else:
                        self.assertEqual(result['status'], 'pass')

    def test_lean(self):
        rows = [[[0, 1], [1]], [[0], []]]
        body, _ = proof('Small', 2, 0, 2, rows)
        header = 'import WalnutLean.NFA\nimport WalnutLean.MaskLiteral\n\n'
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'Small.lean'
            for old, new in [('', ''), ('  start := 0', '  start := 1'),
                             ('  final := mask% "2"', '  final := mask% "0"'),
                             ('def suffixes : List (Word 1) := [[]]',
                              'def suffixes : List (Word 1) := []')]:
                with self.subTest(old=old):
                    self.assertIn(old, body)
                    path.write_text(header+body.replace(old, new, 1))
                    p = subprocess.run(['lean', '-j1', '-DautoImplicit=false',
                                        '-DwarningAsError=true', str(path)], cwd=ROOT,
                                       text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                    if old:
                        self.assertNotEqual(p.returncode, 0)
                        self.assertIn('is false', p.stdout)
                    else:
                        self.assertEqual(p.returncode, 0, p.stdout)
                        self.assertEqual(p.stdout.count('depends on axioms:'), 3)
                        self.assertNotIn('sorryAx', p.stdout)


if __name__ == '__main__':
    unittest.main()

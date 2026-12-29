#!/usr/bin/env python3
"""Optional NumPy tests, plus actual Lean rejection checks with WALNUT_HOME."""

from itertools import product
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import numpy as np

from bulk import example, exported, proof, small
from bundle import ROOT
from walnutlean.columns import programs, route, simulate
from walnutlean.generate import Sequence


class Columns(unittest.TestCase):
    def test_short(self):
        for k in range(1, 19):
            z, o, _ = example(k)
            for col, ops in zip([z, o], programs(z, o)):
                np.testing.assert_array_equal(simulate(ops, len(z)), col)

    def test_all_small(self):
        for n in range(1, 6):
            for values in product(range(n), repeat=n):
                col = np.array(values)
                self.assertTrue(np.array_equal(simulate(route(col), n), col), values)

    def test_larger(self):
        rng = np.random.default_rng(62)
        for n in [7, 8, 9, 31, 32, 257, 8192, 65535]:
            for col in (rng.permutation(n), rng.integers(n, size=n), np.zeros(n, dtype=int)):
                ops = route(col)
                np.testing.assert_array_equal(simulate(ops, n), col)
                self.assertLessEqual(len(ops), 4*(n-1).bit_length())

    def test_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'input.txt'
            text = 'msd_2\n\n0 1\n0 -> 0\n1 -> 1\n\n1 0\n0 -> 1\n1 -> 1\n'
            path.write_text(text)
            z, o, b = exported(path)
            self.assertEqual([z.tolist(), o.tolist(), b.tolist()], [[0, 1], [1, 1], [True, False]])
            path.write_text(text.replace('1 -> 1', '0 -> 1'))
            with self.assertRaises(ValueError):
                exported(path)
            with self.assertRaises(ValueError):
                programs(z, o+1)


@unittest.skipUnless(os.getenv('WALNUT_HOME'), 'set WALNUT_HOME for Lean tests')
class Kernel(unittest.TestCase):
    def check(self, src, reason=None):
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp)/'Check.lean'
            f.write_text(src)
            result = subprocess.run(['lean', '-j1', '-DautoImplicit=false',
                                     '-DwarningAsError=true', str(f)], cwd=ROOT,
                                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if reason:
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(reason, result.stdout)
                self.assertIn('is false', result.stdout)
            else:
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assertIn('depends on axioms:', result.stdout)
                self.assertNotIn('sorryAx', result.stdout)

    def test_mutations(self):
        home = Path(os.environ['WALNUT_HOME'])
        words = {'T': Sequence.load(home/'Word Automata Library/T.txt')}
        plan = small(home, 'a=16 & T[x]!=T[x+a]', 'a', words)
        table = example(4)
        src = proof(plan, words, table, 'Examples.Bulk4', r=4)
        self.assertEqual(src, (ROOT/'Examples/Bulk4.lean').read_text())
        self.check(src)
        self.check(proof(plan, words, table, 'Demo', general=True))
        for name, reason in [('row', 'check rows.size high'), ('route', 'check rows.size low'),
                             ('output', 'projection'), ('edge', 'projection'), ('padding', 'projection')]:
            with self.subTest(damage=name):
                self.check(proof(plan, words, table, 'Demo', damage=name), reason)

    def test_non_alphabetical_hidden_track(self):
        home = Path(os.environ['WALNUT_HOME'])
        plan = small(home, 'y=x+1 & x<2', 'y', {})
        z, o, accept = [0, 2, 2], [1, 2, 2], [True, True, False]
        self.check(proof(plan, {}, tuple(map(np.array, (z, o, accept))), 'Demo'))
        with self.assertRaises(ValueError):
            proof(plan, {}, tuple(map(np.array, (z, o, accept))), 'Demo', budget=1)


if __name__ == '__main__':
    unittest.main(verbosity=2)

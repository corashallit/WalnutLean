#!/usr/bin/env python3
"""Unit tests and real rejection tests. Run with lake env python3 scripts/test.py."""

from pathlib import Path
import subprocess
import tempfile
import unittest

from walnutlean.formula import Parser
from walnutlean.generate import Plan, Sequence
from walnutlean.machines import DFA, backward
from walnutlean.render import packed

ROOT = Path(__file__).resolve().parents[1]


class Syntax(unittest.TestCase):
    def test_precedence(self):
        self.assertEqual(Parser("Ax Ey x<y & y+1=3 => x<2").parse(),
                         Parser("Ax (Ey ((x<y & y+1=3) => x<2))").parse())

    def test_free_variables(self):
        q = Plan("Ex (T[x]!=T[x+aux0] & x<9*l) | y=1")
        # Scope extends through the remainder of the parenthesized expression.
        self.assertEqual(q.root.order, ("aux0", "l", "y"))
        self.assertIn("Eaux1 ", q.root.f.walnut())
        self.assertNotIn("Eaux0 ", q.root.f.walnut())

    def test_coefficients(self):
        a = Parser("2*x+x+5<9*l").parse()
        self.assertEqual(a.args[0].coeff("x"), 3)
        self.assertEqual(a.args[1].coeff("l"), 9)
        self.assertEqual(a.lean({"x": "i", "l": "k"}, {}), "(2 * i + i + 5 < 9 * k)")

    def test_reject_bad_input(self):
        for q in ("", "x+y", "x<y)", "xy = x*y", "x=0*y", "Ax x=",
                  "T[x]=U[x]", "x<y; exit;", "x<3\n#eval 2", "x≤3"):
            with self.subTest(q=q), self.assertRaises(ValueError):
                Plan(q)

    def test_missing_word(self):
        with self.assertRaisesRegex(ValueError, "--word"):
            Plan("T[x]=T[y]").run(ROOT, {})


class Files(unittest.TestCase):
    def test_track_labels_and_missing_edges(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d/'m.gv').write_text('label = "(x,y): x<y";')
            (d/'m.txt').write_text("msd_2 msd_2\n0 0\n0 1 -> 1\n1 1\n")
            m = DFA.load(d, "m", ("y", "x"))
            self.assertTrue(m.run([1]))
            self.assertFalse(m.run([2]))
            self.assertFalse(m.run([1, 1]))
            self.assertFalse(m.run([]))
            with self.assertRaises(ValueError):
                DFA.load(d, "m", ("x", "z"))
            (d/'m.txt').write_text("msd_2 msd_2\n0 0\n0 1 -> 1\n0 1 -> 1\n1 1\n")
            with self.assertRaises(ValueError):
                DFA.load(d, "m", ("x", "y"))

    def test_bad_word(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'T.txt'
            for src in ("lsd_2\n0 0\n", "msd_2\n0 1\n1 -> 0\n",
                        "msd_2\n0 1\n0 -> 1\n1 -> 0\n"):
                path.write_text(src)
                with self.assertRaises(ValueError):
                    Sequence.load(path)

    def test_lift(self):
        lt = DFA(2, ((0, 1, 2, 0), (1,)*4, (2,)*4), (False, True, False))
        graph, paths = backward(lt, DFA.constant(1, True))
        self.assertEqual(len(graph.nodes), 1)
        self.assertIn((1,), paths)
        self.assertEqual(packed([0, 1, 2, 3]), "⟨2, 0xe4⟩")


class Kernel(unittest.TestCase):
    """Confirm the mutations fail for the intended reason, not an import error."""

    def run_proof(self, src):
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp)/'Mutation.lean'
            f.write_text(src)
            return subprocess.run(['lean', '-j1', str(f)], cwd=ROOT, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def test_certificate_damage(self):
        src = (ROOT/'Examples/Padding.lean').read_text()
        control = self.run_proof(src)
        self.assertEqual(control.returncode, 0, control.stdout)
        for name, before, after, reason in (
            ('edge', 'table 2 0x2 ⟨2, 0xaa5524⟩', 'table 2 0x2 ⟨2, 0xaa5520⟩', '.compare lt'),
            ('witness', '[[], [true]]', '[[], [false]]', 'lt.backward'),
            ('no padding', '[[], [true]]', '[[]]', 'lt.backward'),
            ('false answer', '(constant 1 true)', '(constant 1 false)', 'lt.forward'),
        ):
            with self.subTest(name=name):
                self.assertIn(before, src)
                result = self.run_proof(src.replace(before, after))
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(reason, result.stdout)
                self.assertIn('is false', result.stdout)


if __name__ == "__main__":
    unittest.main(verbosity=2)

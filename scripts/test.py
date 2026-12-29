#!/usr/bin/env python3
"""Unit tests and real rejection tests. Run with lake env python3 scripts/test.py."""

import os
from pathlib import Path
import random
import subprocess
import tempfile
import unittest

from bundle import example, standalone
from generate import read_command
from walnutlean.formula import Parser
from walnutlean.generate import Plan, Sequence
from walnutlean.machines import DFA, SubsetIndex, backward, cover, padding, suffix
from walnutlean.parameter import Generalized
from walnutlean.render import packed

ROOT = Path(__file__).resolve().parents[1]


class Syntax(unittest.TestCase):
    def test_carry(self):
        text = 'T[i+k]=T[i+k+n]'
        p = Plan(text, carry=True)
        self.assertEqual(p.root.f.op, 'letters')
        self.assertEqual(len(p.nodes), 1)
        self.assertEqual(p.requests()[p.root.name], (text, ('i', 'k', 'n')))
        self.assertGreater(len(Plan(text).nodes), 1)
        self.assertEqual(Plan('T[i]=T[j]', carry=True).root.f.op, 'seq')
        for text in ['T[x]=T[5*x]', 'T[x]=T[x+4]', 'T[x+1]=@0']:
            self.assertNotEqual(Plan(text, carry=True).root.f.op, 'letters')

    def test_miniscope(self):
        p = Plan('Ey ((T[x+y]!=@0 & z=2) & y>=x)', miniscope=True)
        self.assertFalse(p.rules)  # Both conjuncts depend on y.
        p = Plan('Ey (z=3 & (y>=x & T[z]=@0))', miniscope=True)
        self.assertEqual(p.rules, {'exists_and_left', 'exists_and_right'})
        self.assertEqual(p.root.f, Parser('z=3 & ((Ey y>=x) & T[z]=@0)').parse())
        self.assertEqual(p.root.order, ('x', 'z'))
        self.assertNotIn('Ey', p.requests()[p.root.name][0])
        self.assertEqual(Generalized('Ax (T[x+10]=@3)').value, 10)
        for q in ('T[x]=@', 'T[x]=@y', 'T[x]=@-1', 'T[x]=1'):
            with self.subTest(query=q), self.assertRaises(ValueError):
                Plan(q)

    def test_generalize(self):
        g = Generalized('Ah (2*h+10<h+30-3)')
        self.assertEqual(g.value, 10)
        self.assertEqual(g.plan.query, 'Ah (2*h+h0<h+3*h0-3)')
        for query in ('2*x<20', 'Ax (x<7 | x>9)', '1<1'):
            with self.assertRaises(ValueError):
                Generalized(query)

    def test_precedence(self):
        self.assertEqual(Parser("Ax Ey x<y & y+1=3 => x<2").parse(),
                         Parser("Ax (Ey ((x<y & y+1=3) => x<2))").parse())
        for raw, grouped in (
            ("x=0 | x=1 & x=2", "(x=0 | x=1) & x=2"),
            ("x=0 => x=1 => x=2", "(x=0 => x=1) => x=2"),
        ):
            self.assertEqual(Parser(raw).parse(), Parser(grouped).parse())

    def test_subtraction(self):
        plan = Plan("u<i+n-3")
        self.assertEqual(plan.root.f, Parser("u+3<i+n").parse())
        self.assertEqual(plan.original.pretty({v: v for v in plan.root.order}, {}),
                         "u < i + n - 3")
        for q in ("u<=i+n-3", "u=i+n-3", "u-3<i", "u<i-x", "u<i-1+2"):
            with self.subTest(query=q), self.assertRaises(ValueError):
                Plan(q)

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

    def test_command_and_surface_statement(self):
        q = read_command(ROOT/'Examples/claim0.wal')
        plan = Plan(q)
        self.assertEqual(plan.root.order, ())
        self.assertEqual(plan.requests()[plan.root.name], (q, ()))
        self.assertIn('aux0', plan.root.f.walnut())
        goal = plan.original.pretty({}, {'H8': 'wordH8'})
        self.assertEqual(goal, '∃ i : Nat, ∃ n : Nat, n ≥ 1 ∧ (∀ u : Nat, '
                               'u ≥ i ∧ u < i + n → wordH8.get (u) = wordH8.get (u + n))')
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp)/'bad.wal'
            for text in ('def x "x<2"; exit;', 'def x "x<2": def y "x<3":',
                         'eval x "x<1";', 'def x "x<1"'):
                src.write_text(text)
                with self.assertRaises(ValueError):
                    read_command(src)

    def test_surface_scope(self):
        f = Plan('Ex (x=3 | x=1) & (Ay y>x => y>=x)').original
        self.assertEqual(f.pretty({}, {}), '∃ x : Nat, (x = 3 ∨ x = 1) ∧ '
                         '(∀ y : Nat, y > x → y ≥ x)')

    def test_missing_word(self):
        with self.assertRaisesRegex(ValueError, "--word"):
            Plan("T[x]=T[y]").run(ROOT, {})


class Files(unittest.TestCase):
    def test_download(self):
        self.assertEqual(example('claim0'), (ROOT/'standalone/Claim0.lean').read_text())
        self.assertEqual(example('separation'), (ROOT/'standalone/Separation.lean').read_text())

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
            for text in ('', 'msd_2 msd_2\n0 0 -> 0\n',
                         'msd_2 msd_2\n0 0\n0 0 -> 1\n'):
                (d/'m.txt').write_text(text)
                with self.subTest(text=text), self.assertRaises(ValueError):
                    DFA.load(d, "m", ("x", "y"))

    def test_bad_word(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'T.txt'
            for src in ("", "msd_2\n0 -> 0\n", "lsd_2\n0 0\n", "msd_2\n0 1\n1 -> 0\n",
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


class Subsets(unittest.TestCase):
    def test_suffix_invariants(self):
        # Make independent exact powerset targets, then check all local
        # conditions of the *trimmed* reverse-direction certificates.
        rng = random.Random(47)
        for n in range(2, 9):
            for _ in range(10):
                rows = [[rng.randrange(n) for _ in range(4)] for _ in range(n)]
                rows[0][0] = 0
                a = DFA(2, tuple(map(tuple, rows)), tuple(rng.choice([False, True])
                                                         for _ in rows))
                states, edges = cover(1, frozenset(padding(a)), lambda s, c:
                    frozenset(a.step(q, 2*c+h) for q in s for h in (0, 1)))
                b = DFA(1, tuple(map(tuple, edges)),
                        tuple(any(a.final[q] for q in s) for s in states))
                g, init = suffix(a, b)
                self.assertFalse(any(b.final[q] for q in g.nodes[0][0]))
                self.assertTrue(all(a.final[q] for q in g.nodes[0][1]))
                for (dead, live), row in zip(g.nodes, g.edges):
                    self.assertTrue(0 in dead or any(padding(a).get(q) in init for q in live))
                    for c, j in enumerate(row):
                        bad, good = g.nodes[j]
                        self.assertTrue(all(b.step(q, c) in dead for q in bad))
                        self.assertTrue(all(any(a.step(q, 2*c+h) in live for h in (0, 1))
                                            for q in good))
        with self.assertRaises(ValueError):
            suffix(DFA.constant(2, False), DFA.constant(1, True))

    def test_matches_linear_scan(self):
        sets = [frozenset(i for i in range(5) if n >> i & 1) for n in range(32)]
        index, reference = SubsetIndex(), {}
        with self.assertRaises(ValueError):
            index.witness(frozenset())
        for rank, s in enumerate(reversed(sets)):
            index.remove_supersets(s)
            reference = {k: v for k, v in reference.items() if not s < k}
            index.add(s, rank)
            reference[s] = rank
            for t in sets:
                first = next((v for k, v in reference.items() if k <= t), None)
                self.assertEqual(index.first(t), first)


class Kernel(unittest.TestCase):
    """Confirm the mutations fail for the intended reason, not an import error."""

    def run_proof(self, src):
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp)/'Mutation.lean'
            f.write_text(src)
            return subprocess.run(['lean', '-j1', '-DautoImplicit=false', '-DwarningAsError=true',
                                   str(f)], cwd=ROOT, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    @unittest.skipUnless(os.getenv('WALNUT_HOME'), 'set WALNUT_HOME for stock Walnut tests')
    def test_carry(self):
        home = Path(os.environ['WALNUT_HOME'])
        words = {'T': Sequence.load(home/'Word Automata Library/T.txt')}
        for text in ['T[i+k]=T[i+k+n]', 'T[x]!=T[2*x]', 'T[x+1]!=T[2*x+3]',
                     'T[1]=T[3]', 'Ey (x=1 & T[x+y]=T[y])',
                     'Ax (T[x]!=T[x+8] | T[x]!=T[x+16])']:
            with self.subTest(query=text):
                family = text.startswith('Ax ')
                job = (Generalized if family else Plan)(text, miniscope=True, carry=True)
                plan = job.plan if family else job
                plan.run(home, words, walnut_strategy='Brz')
                code = job.lean('Demo', words, strategy='auto')
                self.assertIn('Carry.proves', code)
                if family:
                    code = standalone(code, 'Demo.query')
                result = self.run_proof(code)
                self.assertEqual(result.returncode, 0, result.stdout)
                if text == 'T[x+1]!=T[2*x+3]':
                    changed = code.replace('false m0', 'true m0')
                    self.assertNotEqual(code, changed)
                    result = self.run_proof(changed)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn('is false', result.stdout)

    @unittest.skipUnless(os.getenv('WALNUT_HOME'), 'set WALNUT_HOME for stock Walnut tests')
    def test_factoring(self):
        home = Path(os.environ['WALNUT_HOME'])
        words = {'T': Sequence.load(home/'Word Automata Library/T.txt')}
        for query in ('Ey (z=3 & (y=x+1 & T[z]=@0))', 'Ax Ey (T[x+y]!=@0 & x=x)',
                      'Ey (T[0]=@1 & y=3)'):
            with self.subTest(query=query):
                plan = Plan(query, miniscope=True)
                self.assertTrue(plan.rules)
                plan.run(home, words, walnut_strategy='Brz')
                code = plan.lean('Demo', words, strategy='auto')
                self.assertIn('theorem normalized', code)
                result = self.run_proof(code)
                self.assertEqual(result.returncode, 0, result.stdout)
                if 'z=3' in query:
                    wrong = code.replace('∃ y : Nat, v_ 1 = 3', '∃ y : Nat, v_ 1 = 4')
                    self.assertNotEqual(wrong, code)
                    self.assertNotEqual(self.run_proof(wrong).returncode, 0)

    @unittest.skipUnless(os.getenv('WALNUT_HOME'), 'set WALNUT_HOME for stock Walnut tests')
    def test_original_predicates(self):
        home = Path(os.environ['WALNUT_HOME'])
        words = {'T': Sequence.load(home/'Word Automata Library/T.txt')}
        for query, answer in (
                ('0=0 | 0=1 & 0=1', False), ('0=1 => 0=0 => 0=1', False),
                ('0<0+1-4', False), ('x < y-4', None),
                ('~x!=x', True), ('T[x+1]=T[x+1]', True), ('T[2*x]=T[x]', True),
                ('Ax Ey (y>=x & T[y]!=T[x])', True)):
            with self.subTest(query=query):
                used = words if 'T' in query else {}
                plan = Plan(query)
                plan.run(home, used)
                machine = plan.root.machine
                if answer is None:
                    self.assertGreater(len(machine.rows), 1)
                else:
                    self.assertEqual(machine.final, (answer,))
                result = self.run_proof(plan.lean('Demo', used))
                self.assertEqual(result.returncode, 0, result.stdout)

    def test_certificate_damage(self):
        src = (ROOT/'Examples/Padding.lean').read_text()
        control = self.run_proof(src)
        self.assertEqual(control.returncode, 0, control.stdout)
        for name, before, after, reason in (
            ('edge', 'table 2 0x2 ⟨2, 0xaa5524⟩', 'table 2 0x2 ⟨2, 0xaa5520⟩', '.compare lt'),
            ('witness', '[[], [true]]', '[[], [false]]', 'lt.backward'),
            ('no padding', '[[], [true]]', '[[]]', 'lt.backward'),
            ('suffix padding', '[[true]]', '[[false]]', 'lt.suffix'),
            ('suffix root', '⟨1, 0x1⟩ ⟨0, 0x0⟩', '⟨1, 0x0⟩ ⟨0, 0x0⟩', 'lt.suffix'),
            ('false answer', '(constant 1 true)', '(constant 1 false)', 'lt.forward'),
        ):
            with self.subTest(name=name):
                self.assertIn(before, src)
                result = self.run_proof(src.replace(before, after))
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(reason, result.stdout)
                self.assertIn('is false', result.stdout)

    @unittest.skipUnless(os.getenv('WALNUT_HOME'), 'set WALNUT_HOME for stock Walnut tests')
    def test_strategies(self):
        home = Path(os.environ['WALNUT_HOME'])
        words = {'T': Sequence.load(home/'Word Automata Library/T.txt')}
        plan = Plan(read_command(ROOT/'Examples/shift26.wal'))
        plan.run(home, words, walnut_strategy='Brz')
        src = plan.lean('Examples.Shift26', words, strategy='auto')
        self.assertIn('.projectSuffix', src)
        self.assertEqual(src, (ROOT/'Examples/Shift26.lean').read_text())
        self.assertEqual(self.run_proof(src).returncode, 0)
        # This answer has both accepting and rejecting states.
        job = Generalized(read_command(ROOT/'Examples/shift28.wal'))
        job.plan.run(home, words)
        src = job.lean('Examples.Shift28', words)
        self.assertEqual(src, (ROOT/'Examples/Shift28.lean').read_text())
        for d in (5, 8):
            job = Generalized(f'Ax (T[x]!=T[x+{d}] | T[x]!=T[x+{2*d}])')
            job.plan.run(home, words)
            src = job.lean('Test', words, strategy='suffix')
            self.assertEqual('¬ (∀ x : Nat' in src, d == 5)
            result = self.run_proof(src)
            self.assertEqual(result.returncode, 0, result.stdout)


if __name__ == "__main__":
    unittest.main(verbosity=2)

"""Tests for the input survey. No downloads, solver calls or local papers needed."""

import unittest

from paper_chains import NamedTrial, chains, expand
from papers import entries, probe, survey
from walnutlean.generate import Plan


class Survey(unittest.TestCase):
    def flags(self, text):
        return [(e.name, f['parsed'], f['chain'], f['with_reg'])
                for e, f, _ in probe(entries('file', text))]

    def test_counts(self):
        text = '''# def inactive "k=1";
  def first “k=1”:
eval second "k=1";
def third "k=1 &
 k=1"::'''
        case, total, tests = survey({'file': text})
        self.assertEqual(case['headers'], 3)
        self.assertEqual(total['distinct'], 2)
        self.assertEqual(total['parsed'], 3)
        self.assertEqual(tests['headers'], 1)

    def test_dependencies(self):
        text = '''eval early "$a(j)";
def a "i = 1";
def b "$a(x+3)";
def c "$b(x,y)";
def d "$a($b(i))";
def a "?msd_fib i=2";
eval late "$a(j)";
eval saved "$b(j)";'''
        self.assertEqual([f[2] for f in self.flags(text)],
                         [False, True, True, False, False, False, False, True])
        jobs = list(chains({'first': text, 'second': 'eval out "$a(i)";'}))
        self.assertEqual([[e.line for e in job] for job in jobs], [[2, 3], [2, 3, 8]])
        self.assertEqual(NamedTrial(jobs[1]).root.order, ('j',))

    def test_reg_is_an_estimate(self):
        text = '''reg foo msd_2 "10*";
def x "$foo(i)";
eval y "$x(k)";'''
        self.assertEqual(self.flags(text), [('x', False, False, True), ('y', False, False, True)])
        self.assertEqual(list(chains({'f': text})), [])

    def test_capture(self):
        body = 'Ek ($f(i,j+k,m) & bnd0=k)'
        called = Plan('Ak k<n => T[i+k]=T[j+k]')
        text = expand(body, {'f': called})
        plan = Plan(text)
        self.assertEqual(set(plan.root.order), {'i', 'j', 'm', 'bnd0'})
        self.assertIn('j+k+bnd1', text)
        self.assertIn('Abnd1', text)

    def test_order_and_coefficients(self):
        self.assertEqual(expand('$a(j+k,2*n)', {'a': Plan('x=3*i')}),
                         '(2*n=j+k+j+k+j+k)')

    def test_shadowed_slice(self):
        text = '''def a "i=2";
def b "$a(x)";
def a "i=3";
eval final "$b(i) & $a(i)";'''
        with self.assertRaisesRegex(ValueError, 'shadowing'):
            NamedTrial(list(chains({'file': text}))[-1])


if __name__ == '__main__':
    unittest.main()

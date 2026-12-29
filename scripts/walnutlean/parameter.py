"""Generalize large additive constants before constructing any automata.

This optimization is optional and untrusted. It asks Walnut a question about
a free parameter, then specializes the resulting Lean proof to the input.
"""

from __future__ import annotations

from math import gcd

from .formula import Parser
from .generate import Plan


class Generalized:
    def __init__(self, query: str, *, miniscope=False, carry=False):
        parser = Parser(query)
        parser.parse()
        self.query = ' '.join(query.split())
        self.original = parser.original
        if self.original.variables:
            raise ValueError('use --generalize with a closed sentence, e.g. Ax (...)')
        # A fresh parameter may occur where the grammar permits an additive
        # term, but never as a coefficient or a truncated subtraction offset.
        matches = list(parser.token.finditer(query))
        literals = [m for i, m in enumerate(matches)
                    if m[0].isdecimal() and int(m[0]) > 1
                    and parser.tokens[i+1:i+2] != ['*']
                    and (not i or parser.tokens[i-1] not in ('-', '@'))]
        self.value = gcd(*(int(m[0]) for m in literals))
        if self.value <= 1:
            raise ValueError('no common factor > 1 among the additive literals > 1')
        name = 'h'
        while name in parser.used:
            name += '0'
        for m in reversed(literals):
            factor = int(m[0]) // self.value
            new = name if factor == 1 else f'{factor}*{name}'
            query = query[:m.start()] + new + query[m.end():]
        self.plan = Plan(query, miniscope=miniscope, carry=carry)
        if self.plan.root.order != (name,):
            raise ValueError('expected exactly one free parameter')

    def lean(self, namespace, sequences, *, strategy='prefix'):
        body = self.plan.lean(namespace+'.Family', sequences, strategy=strategy)
        words = {name: 'Family.word'+name for name in sequences}
        statement = self.original.pretty({}, words)
        root = self.plan.root
        digits = list(map(int, bin(self.value)[2:]))
        yes = root.machine.run(digits)
        if not yes:
            statement = '¬ (' + statement + ')'
        extra = ''
        if len(root.machine.rows) == 1:
            proof = f'Family.query {self.value}'
        else:
            extra = f'def input : Word 1 := {digits}\n\n'
            if yes:
                proof = '(Family.query_spec input).mp (by unfold Machine.accepts; decide +kernel)'
            else:
                proof = (f'fun h => (by unfold Machine.accepts; decide +kernel : ¬ Family.{root.name}.accepts input) '
                         '((Family.query_spec input).mpr h)')
        return (body + f'\n-- Specialize to the original sentence: {self.query}\n'
                f'namespace {namespace}\nopen WalnutLean\n\n{extra}'
                f'theorem query :\n    {statement} :=\n  {proof}\n\nend {namespace}\n')

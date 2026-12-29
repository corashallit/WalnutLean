"""A measurement probe, separate from the generator's input language.

How many candidate chains survive simple inlining? Ask Walnut for the
actual named result. Check it against a fully expanded Lean predicate.
"""

from __future__ import annotations

from itertools import count
import re

from papers import entries, probe
from walnutlean.formula import Parser
from walnutlean.generate import Plan


def substitute(f, env, fresh):
    """Write one application back to Walnut. Rename all local quantifiers."""
    a, op = f.args, f.op

    def term(t):
        parts = []
        for v in t.parts:
            if v.isdecimal():
                parts.append(v)
            elif '*' in v:
                k, var = v.split('*')
                parts.extend([env[var]]*int(k))
            else:
                parts.append(env[v])
        return '+'.join(parts)

    if op in ('all', 'ex'):
        v = next(fresh)
        body = substitute(a[1], {**env, a[0]: v}, fresh)
        quant = 'A' if op == 'all' else 'E'
        return f'({quant}{v} {body})'
    if op == 'not':
        return f'(~{substitute(a[0], env, fresh)})'
    if op in ('and', 'or', 'imp'):
        sym = {'and': '&', 'or': '|', 'imp': '=>'}[op]
        return f'({substitute(a[0], env, fresh)} {sym} {substitute(a[1], env, fresh)})'
    if op in ('output', 'letters'):
        cmp = '=' if a[3] else '!='
        rhs = f'@{a[2]}' if op == 'output' else f'{a[0]}[{term(a[2])}]'
        return f'({a[0]}[{term(a[1])}]{cmp}{rhs})'
    if op == 'lt_sub':
        return f'({term(a[0])}<{term(a[1])}-{term(a[2])})'
    if op not in ('=', '!=', '>=', '<=', '<', '>'):
        raise ValueError(op)
    return f'({term(a[0])}{op}{term(a[1])})'


def expand(body, previous):
    from papers import CALL
    used = set(Parser.token.findall(body))
    fresh = (f'bnd{i}' for i in count() if f'bnd{i}' not in used)

    def apply(m):
        callee = previous[m[1]]
        args = []
        for arg in m[2].split(','):
            parser = Parser(arg)
            args.append(parser.term().text())
            if parser.peek() is not None:
                raise ValueError('bad argument')
        return substitute(callee.original, dict(zip(callee.root.order, args, strict=True)), fresh)

    return CALL.sub(apply, body)


class NamedTrial(Plan):
    """Send the original calls for the root and use inlining for the proof."""

    def __init__(self, chain):
        self.source = chain[-1]
        self.prior = {}
        previous = {}
        for e in chain:
            if not re.fullmatch(r'[a-zA-Z][a-zA-Z0-9]*', e.name) or e.name in previous:
                raise ValueError('unsupported name or shadowing in dependency slice')
            expanded = expand(e.body, previous)
            if e == self.source:
                super().__init__(expanded, carry=True)
            else:
                previous[e.name] = Plan(expanded)
                self.prior[e.name] = (e.body, previous[e.name].root.order)

    def requests(self):
        req = super().requests()
        if self.prior.keys() & req.keys():
            raise ValueError('name clash')
        req[self.root.name] = (self.source.body, self.root.order)
        return {**self.prior, **req}


def chains(corpus):
    for path, text in corpus.items():
        rows = list(entries(path, text))
        for e, flags, deps in probe(rows):
            if flags['chain'] and not flags['parsed']:
                yield [r for r in rows if r.line in deps] + [e]

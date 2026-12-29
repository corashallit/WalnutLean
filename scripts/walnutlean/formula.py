"""Small input fragment for binary automatic words. Lean checks the meaning
of the elaborated formula. This parser is deliberately outside the trusted core.
"""

from __future__ import annotations

from dataclasses import dataclass
import re


@dataclass(frozen=True)
class Sum:
    # Decimal numerals, variables and positive decimal coefficients (e.g. 9*l).
    parts: tuple[str, ...]

    @property
    def variables(self):
        return {x.split('*')[-1] for x in self.parts if not x.isdecimal()}

    def coeff(self, variable):
        return sum(int(t.split('*')[0]) if '*' in t else 1
                   for t in self.parts if t.split('*')[-1] == variable)

    @property
    def offset(self):
        return sum(int(t) for t in self.parts if t.isdecimal())

    @property
    def width(self):
        return max(1+self.offset, sum(self.coeff(t) for t in self.variables))

    def text(self, env=None):
        if env is None:
            return '+'.join(self.parts)
        return ' + '.join(' * '.join(env.get(x, x) for x in t.split('*')) for t in self.parts)


@dataclass(frozen=True)
class Formula:
    op: str
    args: tuple

    @property
    def variables(self):
        if self.op == 'letters':
            return self.args[1].variables | self.args[2].variables
        if self.op == 'output':
            return self.args[1].variables
        if self.op == 'letter':
            return {self.args[1]}
        if self.op in ('ex', 'all'):
            return self.args[1].variables - {self.args[0]}
        if self.op == 'seq':
            return {self.args[1], self.args[2]}
        return set().union(*(a.variables for a in self.args))

    @property
    def children(self):
        return tuple(a for a in self.args if isinstance(a, Formula))

    def pretty(self, env, seqs, precedence=0):
        """Show the original indices and quantifiers in a public Lean theorem."""
        args, op = self.args, self.op
        if op in ('all', 'ex'):
            v = lean_name(args[0])
            binder = '∀' if op == 'all' else '∃'
            body = args[1].pretty({**env, args[0]: v}, seqs)
            out, strength = f'{binder} {v} : Nat, {body}', 0
        elif op == 'not':
            out, strength = '¬ ' + args[0].pretty(env, seqs, 4), 4
        elif op in ('and', 'or', 'imp'):
            symbol, strength = {'and': ('∧', 3), 'or': ('∨', 2), 'imp': ('→', 1)}[op]
            x = args[0].pretty(env, seqs, strength+1)
            y = args[1].pretty(env, seqs, strength)
            out = f'{x} {symbol} {y}'
        elif op in ('letters', 'output'):
            word, x, y, eq = args
            rel = '=' if eq else '≠'
            rhs = str(y) if op == 'output' else f'{seqs[word]}.get ({y.text(env)})'
            return f'{seqs[word]}.get ({x.text(env)}) {rel} {rhs}'
        elif op == 'lt_sub':
            x, y, d = args
            return f'{x.text(env)} < {y.text(env)} - {d.text(env)}'
        else:
            rel = {'<=': '≤', '>=': '≥', '!=': '≠'}.get(op, op)
            return f'{args[0].text(env)} {rel} {args[1].text(env)}'
        return f'({out})' if strength < precedence else out

    def walnut(self):
        a = self.args
        if self.op == 'letters':
            op = '=' if a[3] else '!='
            return f'({a[0]}[{a[1].text()}]{op}{a[0]}[{a[2].text()}])'
        if self.op == 'ex':
            return f'(E{a[0]} {a[1].walnut()})'
        if self.op == 'not':
            return f'(~{a[0].walnut()})'
        if self.op == 'and':
            return f'({a[0].walnut()} & {a[1].walnut()})'
        if self.op == 'letter':
            return f'({a[0]}[{a[1]}]=@{a[2]})'
        if self.op == 'seq':
            op = '=' if a[3] else '!='
            return f'({a[0]}[{a[1]}]{op}{a[0]}[{a[2]}])'
        return f'({a[0].text()}{self.op}{a[1].text()})'

    def lean(self, env: dict[str, str], seqs: dict[str, str]):
        a = self.args
        if self.op == 'letters':
            return f'({self.pretty(env, seqs)})'
        if self.op == 'ex':
            v = 'x_' + a[0]
            body = a[1].lean({**env, a[0]: v}, seqs)
            return f'(∃ {v} : Nat, {body})'
        if self.op == 'not':
            return f'(¬ {a[0].lean(env, seqs)})'
        if self.op == 'and':
            return f'({a[0].lean(env, seqs)} ∧ {a[1].lean(env, seqs)})'
        if self.op == 'letter':
            return f'({seqs[a[0]]}.get ({env[a[1]]}) = {a[2]})'
        if self.op == 'seq':
            s = seqs[a[0]]
            rel = '=' if a[3] else '≠'
            return f'({s}.get ({env[a[1]]}) {rel} {s}.get ({env[a[2]]}))'
        rel = '≤' if self.op == '<=' else self.op
        return f'({a[0].text(env)} {rel} {a[1].text(env)})'


def lean_name(name):
    # Avoid shadowing Lean keywords or declarations used in the proof.
    return name if len(name) == 1 else 'n_' + name


def neg(f):
    return f.args[0] if f.op == 'not' else Formula('not', (f,))


def conj(a, b):
    return Formula('and', (a, b))


def exists(name, body):
    if name not in body.variables:
        return body
    return Formula('ex', (name, body))


def miniscope(f, rules):
    """Push an existential into the single conjunct that uses its variable."""
    if f.op == 'not':
        return neg(miniscope(f.args[0], rules))
    if f.op == 'and':
        return conj(*(miniscope(a, rules) for a in f.args))
    if f.op != 'ex':
        return f

    name, body = f.args

    def push(term):
        if term.op == 'and':
            left, right = term.args
            if name not in left.variables:
                rules.add('exists_and_left')
                return conj(left, push(right))
            if name not in right.variables:
                rules.add('exists_and_right')
                return conj(push(left), right)
        return exists(name, term)

    return push(miniscope(body, rules))


def compare(a, op, b):
    if op == '!=':
        return neg(Formula('=', (a, b)))
    if op in ('>', '>='):
        return Formula('<' if op == '>' else '<=', (b, a))
    return Formula(op, (a, b))


class Parser:
    # Uppercase sequence names are followed by '[', quantified variables
    # begin with a lower-case letter. See docs for the exact fragment.
    token = re.compile(r'[A-Z][a-zA-Z0-9]*(?=\[)|[AE]|[a-z][a-z0-9]*|[0-9]+|'
                       r'!=|<=|>=|=>|[~&|<>=+*(),@\[\]-]')

    def __init__(self, text, *, carry=False):
        self.carry = carry
        s = ''.join(text.split())
        self.tokens = self.token.findall(text)
        if ''.join(self.tokens) != s or not s:
            raise ValueError('unsupported character or empty predicate')
        self.pos = 0
        self.used = set(self.tokens)

    def peek(self):
        return self.tokens[self.pos] if self.pos < len(self.tokens) else None

    def take(self, token=None):
        t = self.peek()
        if t is None or token is not None and t != token:
            raise ValueError(f'expected {token} at token {self.pos}, got {t}')
        self.pos += 1
        return t

    def variable(self):
        v = self.take()
        if not v[0].islower():
            raise ValueError(f'expected a variable at {v}')
        return v

    def term(self):
        parts = []
        while True:
            v = self.take()
            if not v[0].islower() and not v.isdecimal():
                raise ValueError('expected variable or natural number')
            if v.isdecimal():
                v = str(int(v))
                if self.peek() == '*':
                    if v == '0':
                        raise ValueError('use 0 instead of a variable with zero coefficient')
                    self.take('*')
                    v += '*' + self.variable()
            parts.append(v)
            if self.peek() != '+':
                return Sum(tuple(parts))
            self.take('+')

    def index(self):
        self.take('[')
        x = self.term()
        self.take(']')
        return x

    def sequence(self, name):
        x = self.index()
        op = self.take()
        if op not in ('=', '!='):
            raise ValueError('only equality and inequality of outputs are supported')
        if self.peek() == '@':
            self.take()
            k = self.take()
            if not k.isdecimal():
                raise ValueError('expected a natural number after @')
            return Formula('output', (name, x, int(k), op == '='))
        self.take(name)
        y = self.index()
        return Formula('letters', (name, x, y, op == '='))

    def lower_indices(self, name, x, y, eq):
        constraints, indices = [], []
        for s in (x,) if isinstance(y, int) else (x, y):
            if len(s.parts) == 1 and s.parts[0] in s.variables:
                v = s.parts[0]
            else:
                i = 0
                while 'aux' + str(i) in self.used:
                    i += 1
                v = 'aux' + str(i)
                self.used.add(v)
                constraints.append((v, compare(Sum((v,)), '=', s)))
            indices.append(v)
        if isinstance(y, int):
            f = Formula('letter', (name, *indices, y))
            if not eq:
                f = neg(f)
        else:
            f = Formula('seq', (name, *indices, eq))
        for v, c in reversed(constraints):
            f = exists(v, conj(c, f))
        return f

    def atom(self):
        t = self.peek()
        if t == '(':
            self.take()
            a = self.expression()
            self.take(')')
            return a
        if t == '~':
            self.take()
            return Formula('not', (self.atom(),))
        if t in ('E', 'A') and self.tokens[self.pos+1:self.pos+2] != ['[']:
            self.take()
            names = [self.variable()]
            while self.peek() == ',':
                self.take()
                names.append(self.variable())
            f = self.expression()
            for v in reversed(names):
                if v in f.variables:
                    f = Formula('all' if t == 'A' else 'ex', (v, f))
            return f
        if t and t[0].isupper():
            return self.sequence(self.take())
        left = self.term()
        op = self.take()
        if op not in ('=', '!=', '>=', '<=', '<', '>'):
            raise ValueError(f'bad relation {op}')
        right = self.term()
        # A strict upper bound is false when the subtraction underflows,
        # both in Walnut and for Lean's truncated subtraction on Nat.
        if op == '<' and self.peek() == '-':
            self.take()
            d = self.take()
            if not d.isdecimal():
                raise ValueError('expected a constant offset after - in a strict upper bound')
            return Formula('lt_sub', (left, right, Sum((str(int(d)),))))
        return Formula(op, (left, right))

    def expression(self, level=0):
        a = self.atom()
        # Walnut's Operator.put gives & and | equal priority and treats
        # all three binary connectives as left-associative. Lean differs.
        priority = {'=>': 1, '|': 2, '&': 2}
        while self.peek() in priority and priority[self.peek()] >= level:
            op = self.take()
            b = self.expression(priority[op] + 1)
            a = Formula({'&': 'and', '|': 'or', '=>': 'imp'}[op], (a, b))
        return a

    def lower(self, f):
        op, args = f.op, f.args
        if self.carry and op == 'letters':
            left, right = args[1:3]
            # Use the carry rule for short sums only. Large offsets and
            # coefficients could require enormous vectors of states.
            if max(left.width, right.width) <= 4 and left.width+right.width > 2:
                return f
        if op in ('letters', 'output'):
            return self.lower_indices(*args)
        if op == 'lt_sub':
            x, y, d = args
            return compare(Sum(x.parts+d.parts), '<', y)
        if op in ('all', 'ex'):
            body = self.lower(args[1])
            if op == 'all':
                return neg(exists(args[0], neg(body)))
            return exists(args[0], body)
        if op == 'not':
            return neg(self.lower(args[0]))
        if op in ('and', 'or', 'imp'):
            a, b = map(self.lower, args)
            if op == 'and':
                return conj(a, b)
            return neg(conj(neg(a) if op == 'or' else a, neg(b)))
        return compare(args[0], op, args[1])

    def parse(self):
        f = self.expression()
        if self.peek() is not None:
            raise ValueError(f'unexpected token {self.peek()}')
        self.original = f
        return self.lower(f)

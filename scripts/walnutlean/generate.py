"""Compile a supported formula to a sequence of independently checked steps."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import re

from . import render, walnut
from .formula import Formula, Parser, lean_name, miniscope as push_exists
from .machines import DFA, cover


@dataclass
class Sequence:
    path: Path
    rows: list[tuple[int, int]]
    outputs: list[int]

    @classmethod
    def load(cls, path: Path):
        lines = [s for t in path.read_text().splitlines()
                 if (s := t.split('#')[0].strip())]
        if not lines or lines[0] != 'msd_2':
            raise ValueError('expected a single msd_2 DFAO')
        rows, outputs = [], []
        for line in lines[1:]:
            if '->' in line:
                i, k = map(int, line.split('->'))
                if not rows or i not in (0, 1) or rows[-1][i] is not None:
                    raise ValueError(f'bad DFAO transition {line}')
                rows[-1][i] = k
            else:
                k, y = map(int, line.split())
                if k != len(rows) or y < 0:
                    raise ValueError('expected consecutive states and natural outputs')
                rows.append([None, None])
                outputs.append(y)
        if not rows or rows[0][0] != 0 or any(t not in range(len(rows)) for r in rows for t in r):
            raise ValueError('expected a complete machine with a leading-zero loop')
        return cls(path, list(map(tuple, rows)), outputs)

    def lean(self, name):
        step = render.packed(t for row in self.rows for t in row)
        output = render.packed(self.outputs)
        return (f'def {name} : Binary where\n'
                '  start := 0\n'
                f'  step q b := Packed.get {step} (2*q+b)\n'
                f'  output := Packed.get {output}\n\n'
                f'theorem {name}_padded : {name}.Padded := by rfl')


def remap(order, suborder):
    indices = [order.index(t) for t in suborder]
    code = 'Fin.elim0'
    for k, i in enumerate(reversed(indices)):
        code = f'@Fin.cases {k} (fun _ => Fin {len(order)}) {i} ({code})'

    def select(col):
        return sum(((col >> i) & 1) << j for j, i in enumerate(indices))

    return code, select


def check(cert: str, kind='compare'):
    # Projection can have many more hidden-state transitions than visible
    # edges. Keep each kernel reduction local with separate auxiliary lemmas.
    match = re.match(r'(?:(?:pair|triple|lower|suffix)Cover|Carry\.graph) (\d+) (\d+) ', cert)
    arity, rows = map(int, match.groups())
    budget = 600 if kind in ('backward', 'suffix') else 3200
    depth = ((rows * (1 << arity) - 1) // budget).bit_length()
    if not depth:
        return '(by decide +kernel)'
    heads = {'compare': 'Machine.compare', 'forward': 'Machine.forward Machine.compare',
             'carry': 'Carry.check',
             'backward': 'Machine.backward', 'suffix': 'Machine.suffix'}
    lines = ['(by', f'unfold {heads[kind]} Cover.check']
    lines += ['refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩'] * (
        3 if kind == 'forward' else 2)
    lines += ['apply pieces'] + ['all_goals apply Piece.halve'] * depth
    lines.append('all_goals as_aux_lemma => decide +kernel)')
    return '\n      '.join(lines)


@dataclass
class Node:
    name: str
    f: Formula
    order: tuple[str, ...]
    children: tuple[Node, ...]
    machine: DFA | None = None

    def request(self):
        """Use named children so each projection can run with its own strategy."""
        def reference(ch):
            # Walnut writes a definition's tracks in lexicographic order.
            if not ch.order:
                return ch.f.walnut()
            return f'${ch.name}({",".join(sorted(ch.order))})'

        if self.f.op == 'and':
            return f'({reference(self.children[0])} & {reference(self.children[1])})'
        if self.f.op == 'ex':
            return f'(E{self.f.args[0]} {reference(self.children[0])})'
        if self.f.op == 'not':
            return f'(~{reference(self.children[0])})'
        return self.f.walnut()

    def statement(self, seqs):
        env = {t: f'v {i}' for i, t in enumerate(self.order)}
        return self.f.lean(env, seqs)

    def proof(self, sequences, seqs, strategy):
        f, b, n, order = self.f, self.machine, len(self.order), self.order
        if f.op == 'ex':
            (ch,) = self.children
            up, lo, ps = render.project(ch.machine, b, strategy)
            rev = lo.startswith('suffixCover')
            rule, kind = ('projectSuffix', 'suffix') if rev else ('project', 'backward')
            return (f'{ch.name}_spec.{rule} {self.name}\n    ({up})\n'
                    f'    ({lo})\n    {ps} {check(up, "forward")} {check(lo, kind)}')
        if f.op == 'not':
            (ch,) = self.children
            g = cover(n, (0, 0), lambda s, c: (ch.machine.step(s[0], c), b.step(s[1], c)))
            source = f'{ch.name}_spec.compl'
            cert = render.pair(n, g)
        elif f.op == 'and':
            left, right = self.children

            def sub(ch):
                spec = f'{ch.name}_spec'
                if order == ch.order:
                    return spec, lambda c: c
                idx, col = remap(order, ch.order)
                spec = f'({spec}.reindex (m := {n}) ({idx}))'
                return spec, col

            ls, lc = sub(left)
            rs, rc = sub(right)
            g = cover(n, ((0, 0), 0), lambda s, c:
                      ((left.machine.step(s[0][0], lc(c)), right.machine.step(s[0][1], rc(c))),
                       b.step(s[1], c)))
            source = f'({ls}.inter {rs})'
            cert = render.triple(n, g)
        elif f.op == 'letters':
            seq, x, y, eq = f.args
            cert, left, right = render.carry(sequences[seq], b, order, x, y)
            binder = 'v' if n else '_'
            env = {t: f'v {i}' for i, t in enumerate(order)}
            def arg(s):
                return f'fun {binder} => {s.text(env)}'

            index = '(by intro v; simp only [Carry.Index.value, Carry.total] <;> omega)'
            return (f'Carry.proves (n := {n}) {seqs[seq]}_padded {left} {right} '
                    f'{str(eq).lower()} {self.name}\n    ({cert}) {check(cert, "carry")}\n'
                    f'    (f := {arg(x)}) (k := {arg(y)})\n    {index}\n    {index}')
        elif f.op == 'letter':
            seq, x, k = f.args
            m, i = sequences[seq], order.index(x)
            g = cover(n, (0, 0), lambda s, c:
                      (m.rows[s[0]][(c >> i) & 1], b.step(s[1], c)))
            source = f'(Binary.letter_eq (n := {n}) {seqs[seq]}_padded {i} {k})'
            cert = render.pair(n, g)
        elif f.op == 'seq':
            seq, x, y, eq = f.args
            m = sequences[seq]
            i, j = order.index(x), order.index(y)
            symbol = seqs[seq]
            g = cover(n, ((0, 0), 0), lambda s, c:
                      ((m.rows[s[0][0]][(c >> i) & 1], m.rows[s[0][1]][(c >> j) & 1]),
                       b.step(s[1], c)))
            op = 'eq' if eq else 'ne'
            source = f'(Binary.compare_{op} (n := {n}) {symbol}_padded {i} {j})'
            cert = render.triple(n, g)
        else:
            x, y = f.args
            if (f.op == '=' and n == 1 and x.parts == order and
                    len(y.parts) == 1 and y.parts[0].isdecimal()):
                k = int(y.parts[0])
                cert = render.pair(n, render.numeral(b, k))
                return (f'(Numeral.recognizes {k}).transfer {self.name}\n'
                        f'    ({cert}) {check(cert)}')
            coeffs = [x.coeff(t) - y.coeff(t) for t in order]
            const = sum(int(t) for t in x.parts if t.isdecimal()) - sum(
                int(t) for t in y.parts if t.isdecimal())
            ts = ', '.join(f'({i}, {k})' for i, k in enumerate(coeffs) if k)
            op = {'=': 'eq', '<': 'lt', '<=': 'le'}[f.op]
            cert = render.pair(n, render.linear(b, coeffs, const))
            return (f'by\n  have h := (Linear.recognizes (n := {n}) .{op} [{ts}] ({const})).transfer '
                    f'{self.name}\n    ({cert}) (by decide +kernel)\n'
                    '  intro w\n  rw [h w]\n  simp [Linear.test, Terms.dot] <;> omega')
        return f'{source}.transfer {self.name}\n    ({cert}) {check(cert)}'

    def output(self, sequences, seqs, strategy):
        desc = f'({", ".join(self.order)}): {self.f.walnut()}'
        spec = self.statement(seqs)
        proof = self.proof(sequences, seqs, strategy)
        binder = "v" if self.order else "_"
        return (f'-- {desc}\ndef {self.name} := {render.render_table(self.machine)}\n\n'
                f'theorem {self.name}_spec : {self.name}.Recognizes (fun {binder} => {spec}) :=\n  {proof}')


class Plan:
    def __init__(self, query: str, *, miniscope=False, carry=False):
        self.nodes = {}
        self.query = ' '.join(query.split())
        parser = Parser(query, carry=carry)
        self.normal = parser.parse()
        self.rules = set()
        expr = push_exists(self.normal, self.rules) if miniscope else self.normal
        self.original = parser.original
        self.root = self.insert(expr, tuple(sorted(expr.variables)))

    def insert(self, expr, order):
        key = (expr, order)
        if key not in self.nodes:
            children = []
            for ch in expr.children:
                suborder = (expr.args[0], *order) if expr.op == 'ex' else tuple(
                    a for a in order if a in ch.variables)
                children.append(self.insert(ch, suborder))
            name = f'm{len(self.nodes)}'
            self.nodes[key] = Node(name, expr, order, tuple(children))
        return self.nodes[key]

    def requests(self):
        # With no rewrite the original query is the final step. Otherwise
        # Lean will check the rewrite against the original statement.
        if self.rules:
            return {node.name: (node.request(), node.order) for node in self.nodes.values()}
        return {node.name: (self.query if node is self.root else node.f.walnut(), node.order)
                for node in self.nodes.values()}

    def run(self, home, sequences, keep=None, *, walnut_strategy=None, timeout=180):
        needed = {node.f.args[0] for node in self.nodes.values()
                  if node.f.op in ('seq', 'letter', 'letters')}
        if missing := sorted(needed - sequences.keys()):
            raise ValueError(f'supply each missing sequence via --word: {missing}')
        words = {name: seq.path for name, seq in sequences.items()}
        projections = ({n.name for n in self.nodes.values() if n.f.op == 'ex'}
                       if self.rules else None)
        machines, secs = walnut.run(home, self.requests(), words, keep=keep,
                                    strategy=walnut_strategy, timeout=timeout, apply_to=projections)
        for node in self.nodes.values():
            node.machine = machines[node.name]
        return secs

    def lean(self, namespace: str, sequences: dict[str, Sequence], *, strategy='prefix'):
        if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*', namespace):
            raise ValueError('invalid namespace')
        if any(not re.fullmatch(r'[A-Z][A-Za-z0-9]*', name) for name in sequences):
            raise ValueError('invalid sequence name')
        seqs = {name: 'word' + name for name in sequences}
        imports = 'import WalnutLean'
        if any(node.f.op == 'letter' for node in self.nodes.values()):
            imports += '\nimport WalnutLean.Letter'
        if any(node.f.op == 'letters' for node in self.nodes.values()):
            imports += '\nimport WalnutLean.Carry'
        header = (f'{imports}\n\n-- Generated by WalnutLean. The proof obligations are '
                  f'checked by the Lean kernel.\n-- Query: {self.query.strip()}\n'
                  f'namespace {namespace}\nopen WalnutLean\n\n'
                  'set_option maxRecDepth 4096\nset_option maxHeartbeats 400000')
        parts = [header]
        for name, s in sequences.items():
            parts.append(s.lean(seqs[name]))
        for node in self.nodes.values():
            parts.append(node.output(sequences, seqs, strategy))
        root = self.root
        lemma_name = root.name + '_spec'
        if self.rules:
            env = {t: f'v {i}' for i, t in enumerate(root.order)}
            prop = self.normal.lean(env, seqs)
            binder = 'v' if root.order else '_'
            parts.append(f'theorem normalized : {root.name}.Recognizes (fun {binder} =>\n'
                         f'    {prop}) := by\n'
                         f'  intro w\n  rw [{lemma_name} w]\n'
                         f'  simp only [{", ".join(sorted(self.rules))}]')
            lemma_name = 'normalized'
        if len(root.machine.rows) == 1:
            value = root.machine.final[0]
            names = ['u_' + t for t in root.order]
            term = 'Fin.elim0'
            for k, var in enumerate(reversed(names)):
                term = f'@Fin.cases {k} (fun _ => Nat) {var} ({term})'
            binder = ' (' + ' '.join(names) + ' : Nat)' if names else ''
            body = self.normal.lean(dict(zip(root.order, names)), seqs)
            negation, lemma = ('', 'ofTrue') if value else ('¬ ', 'ofFalse')
            parts.append(f'theorem result{binder} : {negation}{body} :=\n'
                         f'  {lemma} {lemma_name} ({term})')
        # Relate the user's indices and connectives to the normalized predicate.
        if len(root.machine.rows) == 1:
            args = [lean_name(t) for t in root.order]
            binder = ' (' + ' '.join(args) + ' : Nat)' if args else ''
            prop = self.original.pretty(dict(zip(root.order, args)), seqs)
            if not value:
                prop = f'¬ ({prop})'
            call = ' '.join(['result'] + args)
            parts.append(f'theorem query{binder} :\n    {prop} := by\n'
                         f'  walnut_query {call}')
        else:
            env = {t: f'v_ {i}' for i, t in enumerate(root.order)}
            prop = self.original.pretty(env, seqs)
            parts.append(f'theorem query_spec : {root.name}.Recognizes (fun v_ =>\n    {prop}) := by\n'
                         f'  intro w\n  walnut_query {lemma_name} w')
        parts.append(f'end {namespace}\n')
        return '\n\n'.join(parts)

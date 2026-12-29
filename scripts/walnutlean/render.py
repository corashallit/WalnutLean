"""Pure rendering of finite tables as Lean data. No solver is part of replay."""

from itertools import accumulate, chain

from .machines import DFA, Graph, backward, cover, forward


def packed(values):
    xs = list(values)
    k = max(xs, default=0).bit_length()
    if any(x < 0 for x in xs):
        raise ValueError('negative index')
    # Pack once with Python big integers. The checker trusts no width/count.
    z = sum(x << (i*k) for i, x in enumerate(xs))
    return f'⟨{k}, {z:#x}⟩'


def render_table(a: DFA):
    if len(a.rows) == 1:
        return f'constant {a.arity} {str(a.final[0]).lower()}'
    outputs = sum(int(x) << i for i, x in enumerate(a.final))
    return f'table {a.arity} {outputs:#x} {packed(chain.from_iterable(a.rows))}'


def pair(n: int, g: Graph):
    a, b = zip(*g.nodes)
    return (f'pairCover {n} {len(a)} {packed(a)} {packed(b)} '
            f'{packed(chain.from_iterable(g.edges))}')


def triple(n: int, g: Graph):
    ab, c = zip(*g.nodes)
    a, b = zip(*ab)
    return (f'tripleCover {n} {len(a)} {packed(a)} {packed(b)} {packed(c)} '
            f'{packed(chain.from_iterable(g.edges))}')


def lower(n: int, g: Graph):
    visible, states = zip(*g.nodes)
    offsets = accumulate(map(len, states), initial=0)
    members = chain.from_iterable(map(sorted, states))
    return (f'lowerCover {n} {len(visible)} {packed(visible)} {packed(offsets)} '
            f'{packed(members)} {packed(chain.from_iterable(g.edges))}')


def paths(ps):
    return '[' + ', '.join('[' + ', '.join(str(bool(b)).lower() for b in p) + ']'
                           for p in ps) + ']'


def linear(target: DFA, coeffs: list[int], const: int) -> Graph:
    r = sum(map(abs, coeffs)) + abs(const) + 1

    def update(st, col):
        q, d = st
        delta = sum(c * ((col >> i) & 1) for i, c in enumerate(coeffs))
        return max(0, min(2*r, 2*q-r+delta)), target.step(d, col)

    return cover(target.arity, (r, 0), update)


def project(a: DFA, b: DFA):
    fwd = forward(a, b)
    back, init = backward(a, b)
    return pair(a.arity, fwd), lower(b.arity, back), paths(init)


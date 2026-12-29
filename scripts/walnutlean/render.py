"""Pure rendering of finite tables as Lean data. No solver is part of replay."""

from itertools import accumulate, chain

from .machines import DFA, Graph, SearchLimit, backward, cover, forward, suffix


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


def suffix_table(n: int, g: Graph):
    def lists(data):
        offsets = accumulate(map(len, data), initial=0)
        members = chain.from_iterable(map(sorted, data))
        return f'{packed(offsets)} {packed(members)}'

    bad, good = zip(*g.nodes)
    return (f'suffixCover {n} {len(g.nodes)} {lists(bad)} {lists(good)} '
            f'{packed(chain.from_iterable(g.edges))}')


def paths(ps):
    return '[' + ', '.join('[' + ', '.join(str(bool(b)).lower() for b in p) + ']'
                           for p in ps) + ']'


def carry(word, b, order, x, y):
    def tracks(s):
        return [i for i, t in enumerate(order) for _ in range(s.coeff(t))]

    def index(s):
        return f'⟨{tracks(s)}, {s.offset}⟩'

    def initial(s):
        states = [0]
        for j in range(1, s.width):
            states.append(word.rows[states[j//2]][j % 2])
        return tuple(states)

    left, right = tracks(x), tracks(y)

    def update(states, c, indices):
        d = sum((c >> i) & 1 for i in indices)
        return tuple(word.rows[states[j//2]][j % 2] for j in range(d, d+len(states)))

    def step(p, c):
        return b.step(p[0], c), update(p[1], c, left), update(p[2], c, right)

    g = cover(len(order), (0, initial(x), initial(y)), step)
    target, xs, ys = zip(*g.nodes)
    cert = (f'Carry.graph {len(order)} {len(g.nodes)} {x.width} {y.width} '
            f'{packed(target)} {packed(chain.from_iterable(xs))} '
            f'{packed(chain.from_iterable(ys))} {packed(chain.from_iterable(g.edges))}')
    return cert, index(x), index(y)


def linear(target: DFA, coeffs: list[int], const: int) -> Graph:
    r = sum(map(abs, coeffs)) + abs(const) + 1

    def update(st, col):
        q, d = st
        delta = sum(c * ((col >> i) & 1) for i, c in enumerate(coeffs))
        return max(0, min(2*r, 2*q-r+delta)), target.step(d, col)

    return cover(target.arity, (r, 0), update)


def numeral(target: DFA, k: int) -> Graph:
    prefixes = {0}
    while k:
        prefixes.add(k)
        k //= 2

    def update(state, col):
        q, b = state
        x = 2*(q-1) + col
        return (x+1 if q and x in prefixes else 0), target.step(b, col)

    return cover(1, (1, 0), update)


def choose(a: DFA, b: DFA, strategy: str):
    """Try the two orientations with a growing search budget.

    Never finish an exponential search just to compare it to a small proof.
    The score estimates certificate cost. Soundness is independent of it.
    """
    if strategy == 'prefix':
        return 'prefix', *backward(a, b)
    if strategy == 'suffix':
        return 'suffix', *suffix(a, b)
    if strategy != 'auto':
        raise ValueError(f'unknown projection strategy {strategy}')
    limit, choices = 64, {}
    while True:
        for name, f in (('prefix', backward), ('suffix', suffix)):
            if name in choices:
                continue
            try:
                graph, init = f(a, b, limit)
            except SearchLimit:
                continue
            facts = sum(2 + len(live) + (len(dead) if name == 'suffix' else 0)
                        for dead, live in graph.nodes)
            weight = facts + sum(map(len, init)) // len(b.alphabet)
            choices[name] = (weight, graph, init)
        # A handful of very dense suffix labels need not beat a larger
        # sparse prefix proof. Give the other search a bounded second try.
        if choices:
            key = min(choices, key=lambda k: choices[k][0])
            if len(choices) == 2 or choices[key][0] <= 4 * limit:
                return key, *choices[key][1:]
        limit *= 4


def project(a: DFA, b: DFA, strategy='prefix'):
    fwd = forward(a, b)
    direction, back, init = choose(a, b, strategy)
    render = lower if direction == 'prefix' else suffix_table
    return pair(a.arity, fwd), render(b.arity, back), paths(init)


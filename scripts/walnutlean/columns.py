"""Untrusted programs for applying a DFA column to many bits at once."""

import numpy as np


def packed(bits):
    return int.from_bytes(np.packbits(bits, bitorder='little').tobytes(), 'little')


def literal(x):
    return f'mask% "{x:x}"'


def planes(col):
    k = (len(col)-1).bit_length()
    return ',\n    '.join(literal(packed((col >> j) & 1)) for j in reversed(range(k)))


def permutation(dest):
    """Route a permutation of 2^k points through a Beneš network.

    At each stage pair rows differing by bit j. Both the input pairs and
    the output pairs must split between the two subnetworks. Their union
    consists of even cycles. Color alternating points alike by computing
    minima on the orbits of a two-edge step, using pointer doubling.
    """
    n = len(dest)
    rows = np.arange(n)
    left, right = [], []
    k = (n-1).bit_length()
    for j in range(k-1):
        d = 1 << j
        mate = rows ^ d
        inv = np.empty_like(dest)
        inv[dest] = rows
        step = inv[dest ^ d] ^ d
        rep = rows
        for _ in range(k-j-1):
            rep = np.minimum(rep, rep[step])
            step = step[step]
        color = (rep > rep[mate]).astype(np.int64)*d
        left.append(('exchange', d, packed(((rows & d) == 0) & (color != 0))))
        right.append(('exchange', d, packed(((rows & d) == 0) & (color[inv] != 0))))
        sub = np.empty_like(dest)
        sub[(rows & ~d) + color] = (dest & ~d) + color
        dest = sub
    if k:
        left.append(('exchange', n//2, packed(dest[:n//2] != rows[:n//2])))
    return left + right[::-1]


def expand(dest, n):
    """Route consecutive rows to strictly increasing destinations."""
    rows = np.arange(len(dest))
    delta = dest - rows
    moves = []
    # Displacements are nondecreasing. After each high bit the positions
    # remain strictly increasing, so a switch never has conflicting users.
    for j in reversed(range(int(delta.max()).bit_length())):
        d = 1 << j
        active = (delta & d) != 0
        mask = np.zeros(n, dtype=np.uint8)
        mask[rows[active]] = 1
        moves.append(('fromAbove', d, packed(mask)))
        rows[active] += d
    return moves


def compact(ids):
    """Route sorted rows to consecutive group indices, merging duplicates."""
    rows = np.arange(len(ids))
    delta = rows - ids
    moves = []
    # After the low bits are applied, two rows at the same position have
    # equal group indices: they differ by less than 2^j and are congruent
    # mod 2^j. Group indices increase by at most one per row.
    for j in range(int(delta.max()).bit_length()):
        d = 1 << j
        active = (delta & d) != 0
        rows[active] -= d
        mask = np.zeros(len(ids), dtype=np.uint8)
        mask[rows[active]] = 1
        moves.append(('fromBelow', d, packed(mask)))
    return moves


def route(dest):
    """Any column: sort by destination, merge duplicates, scatter once."""
    n = len(dest)
    size = 1 << (n-1).bit_length()
    order = np.argsort(dest, kind='stable')
    rank = np.arange(size)
    rank[order] = np.arange(n)
    distinct, ids = np.unique(dest[order], return_inverse=True)
    program = permutation(rank) + compact(ids) + expand(distinct, n)
    return [op for op in program if op[2]]


def simulate(ops, n):
    """Expand a program for testing. The proof uses Bulk.check instead."""
    size = 1 << (n-1).bit_length()
    rows = np.arange(n)
    for kind, d, bits in ops:
        mask = np.unpackbits(np.frombuffer(bits.to_bytes((size+7)//8, 'little'), dtype=np.uint8),
                             bitorder='little')
        up = (kind != 'fromBelow') & (mask[rows] != 0)
        down = (kind != 'fromAbove') & (rows >= d) & (mask[rows-d] != 0)
        rows = np.where(down, rows-d, np.where(up, rows+d, rows))
    return rows


def repeated(zero, one):
    """Shorter program when the second block repeats a prefix of the first."""
    n = len(zero)
    starts = np.flatnonzero(zero == 0)
    if len(starts) != 2:
        return None
    split = int(starts[1])
    first = zero[:split]
    if np.any(np.diff(first) <= 0) or not np.array_equal(zero[split:], first[:n-split]):
        return None
    extra = np.zeros(n, dtype=np.uint8)
    extra[zero[one != zero]] = 1
    if not np.array_equal(zero + extra[zero], one):
        return None
    low = [('fromBelow', split, (1 << (n-split)) - 1)] + expand(first, n)
    high = low + [('fromAbove', 1, packed(extra))]
    return low, high


def programs(zero, one, general=False):
    n = len(zero)
    if n == 0 or len(one) != n or min(zero.min(), one.min()) < 0 or max(zero.max(), one.max()) >= n:
        raise ValueError('expected a nonempty complete table with in-range destinations')
    special = None if general else repeated(zero, one)
    return special or (route(zero), route(one))

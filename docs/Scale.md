# Must we check a million states?

Here is a question about the Thue–Morse word `T`. Can three letters spaced
$2^{28}$ apart all be equal? To rule it out we want

```text
def shift28 "Ax (T[x]!=T[x+268435456] | T[x]!=T[x+536870912])":
```

Even the first comparison, taken on its own, needs **exactly 1,346,269
states** in a minimal complete deterministic automaton reading the binary
digits of `x` most significant first. [Lean proves the lower bound](../Examples/StateBound.lean#L134)
and [constructs a matching machine](../Examples/StateOptimal.lean#L85).
Changing minimization algorithms cannot make that table small.

Need the actual 1,346,269-row table? [Check the table itself](Bulk.md).
If the goal is just the statement about three letters, there are much
smaller proofs.

## Leave the distance free

Run this from the repository root with a built Walnut checkout.

```sh
python3 scripts/generate.py --walnut ../Walnut --word T --generalize \
  --command Examples/shift28.wal --namespace Examples.Shift28 -o /tmp/Shift28.lean
lake env lean /tmp/Shift28.lean
```

Before asking Walnut for any tables, `--generalize` factors out the common
distance and asks

```text
Ax (T[x]!=T[x+h] | T[x]!=T[x+2*h])
```

This time the largest machine passed to Lean has **24 states**, counting
a rejecting sink for missing edges. Walnut’s answer accepts a `1` followed
by any number of zeros, allowing leading zeros. The checked-in
[proof](../Examples/Shift28.lean#L123) ends by feeding it the 29 digits of
$2^{28}$. The last theorem contains the two numbers in the original command.

The same calculation answers a better question. The steps `h` for which
no monochromatic triple occurs anywhere are **exactly the powers of two**.
See the [Lean proof reading the answer machine](../Examples/Distances.lean#L52)
or the [direct proof](../Examples/DirectConverse.lean#L75) from the
[recursive definition](../Examples/ThueMorseDef.lean).

This transformation works here because the two-variable relation has a
small machine. In general an extra input track can be expensive.
The option handles closed sentences whose additive literals larger than
one share a common factor. It leaves coefficients and subtraction offsets
alone. Walnut sees the generalized question. Lean checks the specialization.

## Where does 1,346,269 come from?

Write $P_r(x)$ for $T[x] \ne T[x+2^r]$. The two rules for Thue–Morse give

$$
P_{r+1}(2x+b) = P_r(x) \quad (b=0,1),\qquad
P_0(2x) = 1,\quad P_0(2x+1) = 1-P_0(x).
$$

Read a prefix representing `x` and pause. Appending zero, one, …, `r`
zero bits reveals the answers $P_r(x), P_{r-1}(x), \ldots, P_0(x)$.
Two prefixes that disagree on even one answer must be in different
states, since the same continuation distinguishes them.

These answers are the last $r+1$ values of $P_0$ as we read the prefix,
padding on the left as needed. A zero input bit forces a yes. A one bit
flips the previous answer. Thus we can realize every history with no two
consecutive noes. Start with yes at the empty word and use a zero bit for
each desired yes and a one bit for each desired no.

There are $F_{r+3}$ histories, with $F_0=0,F_1=1$. This follows by
splitting a history according to whether it ends in yes or in yes-no.
For $r=28$ this gives $F_{31}=1{,}346{,}269$. Keeping the history is also
sufficient. [The Lean implementation](../Examples/StateOptimal.lean)
computes the next state from an index without storing the transition table.

## What if the tables are already small?

The same problem at distance $2^{26}$ has a different Walnut formulation.
Keep `x` free and ask if *either* distance supplies a different letter.

```text
def shift26 "Ey ((y=67108864 | y=134217728) & T[x]!=T[x+y])":
```

Here the last step hides `y`. The source has 30 states plus a rejecting
sink and the answer accepts everything. The hard direction is to prove
that every `x` really has a witness. Using the **same** two tables, the
generator can give Lean two different proofs.

| Certificate for that direction | Nodes | Listed source states across all nodes |
| --- | ---: | ---: |
| [Read prefixes](../WalnutLean/Projection.lean) | 3,329 | 57,793 |
| [Read suffixes](../WalnutLean/Suffix.lean) | 29 | 58 |

Both node counts are optimal. [Why the gap grows exponentially](Separation.md)
explains the argument and gives a single Lean file to check it.

A prefix records states the hidden digits can reach so far. A suffix
records states from which a choice of hidden digits will finish successfully.
With a nonconstant answer it can also record states from which the answer
machine rejects that suffix. Both proofs allow `y` to have more digits
than `x`. The [other inclusion](../Examples/Shift26.lean#L104) uses the
same 31-node graph in both runs.

Walnut already supports Brzozowski’s double reversal. Use it for the
search in this example. Independently, `--projection auto` tries both
certificate directions with growing budgets and estimates their cost.

```sh
python3 scripts/generate.py --walnut ../Walnut --word T --walnut-strategy Brz \
  --projection auto --command Examples/shift26.wal --namespace Examples.Shift26 \
  -o /tmp/Shift26.lean
lake env lean /tmp/Shift26.lean
```

For a short [direct induction](../Examples/Direct.lean#L20), halve the
distance and the start together. If the start is odd all three letters
flip, so equality is preserved. At distance one every triple contains
an adjacent pair beginning at an even index. That pair always differs.
For this question the induction works for every exponent at once.

## Check the claims

```sh
lake build Examples.StateOptimal Examples.Distances Examples.DirectConverse Examples.ShiftBound Examples.Separation
lake env lean Tests/ScaleAudit.lean
```

The [audit](../Tests/ScaleAudit.lean) checks both approaches against the
same statements and prints their axioms. No Walnut installation is needed.

# Checking the two indices in a square

Ask Walnut where a length-`n` block repeats immediately in the Thue–Morse word.

```text
def squares "Ak k<n => T[i+k]=T[i+k+n]":
```

The answer is a six-state machine on `i,n`. It also accepts every pair
with `n=0`. [The last theorem](../Examples/Squares.lean#L70) identifies
the language of that machine with the formula above, for all binary inputs.

What should Lean have to check to get that theorem? One option is to give
`i+k` and `i+k+n` their own names, check addition twice, compare the two
letters and then hide both names. The `--carry` option skips those two
quantifiers. It gives Lean a proof of the [letter comparison itself](../Examples/Squares.lean#L33).

## How the extra states help

Suppose the digits read so far give `s=i+k`. Keep the states of the word
automaton at `s` and `s+1`. The next bits of `i` and `k` add up to 0, 1 or 2,
so the new sum is `2s`, `2s+1` or `2s+2`. In the last case, follow the
zero edge from the state at `s+1`. The state at the new sum plus one
can be updated from the same two old states. The longer sum `i+k+n`
needs three states.

Walnut supplies the machine comparing the letters. Python labels a graph
with those five word states and a state of the comparison machine.
[Lean checks](../WalnutLean/Carry.lean) the initial labels, every
successor and the output at each node. Induction on the input word
establishes the comparison at all indices. This proof works for any of
the supported word automata.

## What changed here?

This is [test169](https://github.com/Walnut-Theorem-Prover/Walnut/blob/88536d23c71cda7062a3e9b3abf36e21d05d9313/src/test/java/Main/IntegrationTest.java#L273)
in Walnut's test suite. Both runs used `--projection auto`.

| Check | Separate indices | `--carry` |
| --- | ---: | ---: |
| Machines requested from Walnut | 12 | 6 |
| Projections checked | 3 | 1 |
| Edges across all proof graphs | 3,168 | 1,016 |

The generator currently tries this rule for equalities and inequalities
between two letters of the same word. For an index with `m` summands
(counted with multiplicity) and constant term `c`, the width is
`max(m,c+1)`. If either width exceeds four, it falls back to explicit
arithmetic. A tuple of many word states can itself get expensive.

```sh
python3 scripts/generate.py --walnut ../Walnut --word T --carry --projection auto \
  --namespace Examples.Squares 'Ak k<n => T[i+k]=T[i+k+n]' -o /tmp/Squares.lean
diff -u Examples/Squares.lean /tmp/Squares.lean
lake build WalnutLean
lake env lean /tmp/Squares.lean
```

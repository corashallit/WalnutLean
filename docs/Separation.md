# Two proofs of the same projection

A question for a Walnut user. If a calculation ends in a one-state
automaton, how big a proof do you need to check that answer?

For this Thue–Morse example, the answer depends dramatically on which
way you read the digits. Keep the input machine, the output machine
and even the forward inclusion proof fixed. At $r=100$ the smallest
prefix certificate has **3,626,169,232,672 nodes**. The smallest suffix
certificate has **103**.

[Check the proof in one Lean file](https://raw.githubusercontent.com/corashallit/WalnutLean/main/standalone/Separation.lean)
with `lean Separation.lean`. The [main theorem](../Examples/Separation.lean#L26)
gives exact counts for every $r$. [The last few theorems](../Examples/Separation.lean#L74)
use both kinds of certificate to prove the same result about natural numbers.

## The experiment

Here is the case $r=26$ in Walnut.

```text
[strategy * Brz]def shift26 "Ey ((y=67108864 | y=134217728) & T[x]!=T[x+y])"::
```

In general the allowed distances are $2^r$ and $2^{r+1}$. For each start
$x$ at least one of the two distances gives a different letter.
Walnut returns a machine accepting every $x$. The easy direction of
the proof forgets $y$. The interesting direction has to supply a witness
for every $x$, including witnesses with more digits than $x$.

We compare two specific rules for this direction. Each uses a finite
deterministic graph with a distinguished root and one edge per visible
digit at every node. Lean checks local conditions on the labels, then
uses induction to cover words of every length.

* A [prefix label](../WalnutLean/Projection.lean) lists source states
  reachable by some choices of the hidden digits so far. At least one
  listed state must accept if we stop here.
* A [suffix label](../WalnutLean/Suffix.lean) lists source states from
  which some choice of the hidden digits finishes successfully. At least
  one listed state must be reachable using only leading padding.

In either case the list may omit states. Both minima below allow arbitrary
amounts of pruning, arbitrary node numbering and arbitrary padding paths.

| Exponent $r$ | Source states including sink | Minimum prefix nodes | Minimum suffix nodes |
| ---: | ---: | ---: | ---: |
| 4 | 9 | 7 | 7 |
| 12 | 17 | 65 | 15 |
| 20 | 25 | 616 | 23 |
| 26 | 31 | 3,329 | 29 |
| 48 | 53 | 1,618,192 | 51 |
| 100 | 105 | 3,626,169,232,672 | 103 |

The lower bounds hold for **any correct source machine** in the checker.
The matching constructions use [one particular machine](../Examples/TwoDistances.lean)
with at most $r+5$ reachable states. The lower bounds also apply directly
to [Walnut’s table at 26](../Examples/ShiftBound.lean).

## What a prefix must remember

Write $P_i(x)$ for the yes/no answer to $T[x]\ne T[x+2^i]$. Doubling
the start and the distance preserves the answer, as does adding one to
the doubled start. Consequently the history

$$
H(x) = (P_0(x),P_1(x),\ldots,P_{r+1}(x))
$$

shifts one place to the right on each new input bit. Prepend a yes
on zero, and the opposite of the previous first answer on one.
Every string of yeses and noes without adjacent noes is possible.

Now suppose two prefixes reach the same proof node. The label must
supply a common accepting source state. **An accepting state tells us
which distance was used.** Append a zero to both tracks. The letters
still differ, but only the smaller distance doubles to another allowed
distance. A deterministic state cannot give two different answers to
that test.

Since the proof graph itself is deterministic, we can apply the test
after any common continuation.

1. After appending $r-i$ zeros, the two histories must have a common yes
   at position $i$ or $i+1$. This holds for every adjacent pair.
2. After appending a one and then $r$ zeros, the available choices are
   the negation of $P_0$ and $P_0$ itself. The two first answers must agree.

Prepend the opposite of the first answer to each history. The resulting
strings have length $r+3$. The two conditions say that each adjacent
pair in the extended strings has a common yes.

Call a string *maximal* if its noes are a maximal set of nonadjacent
positions. Any two different maximal strings fail the common-yes test.
Otherwise the union of their noes would still have no adjacent positions.
Every maximal string of length at least two starts with opposite answers,
so dropping the first answer gives a realizable history.

The number $M(n)$ of maximal strings has initial values $1,1,2$ at
$n=0,1,2$. Longer strings start with no-yes or yes-no-yes, followed
by a maximal string. Thus

$$
M(n+3) = M(n+1) + M(n).
$$

This gives [at least $M(r+3)$ prefix nodes](../Examples/PrefixBound.lean#L138).
It also gives [a construction with precisely that many](../Examples/PrefixOptimal.lean).
After a step, extend the set of noes to a maximal one. This only drops
possible witnesses, preserves the first answer, and keeps a yes in
every adjacent pair. [Lean checks the pruning rule](../Examples/Histories.lean#L133).

## Why a suffix can forget so much

The source has two states before the first hidden one, recording whether
$P_0$ holds. Seeing a hidden one when the updated answer is yes starts a
counter at state 2. Each trailing hidden zero increments it. A second one
or an excessive count goes to the sink. States $r+2$ and $r+3$ accept.

Start the suffix proof with just that accepting pair. Reading either
visible digit from the right lets us move the pair down by one until
we reach $(0,1)$, where we stay. This gives [a chain of $r+3$ nodes](../Examples/SuffixBound.lean)
with two states per label.

To see why the chain cannot be shorter, read $r$ zeros and then a one
from the right. At every stop so far, a successful lift needs a nonzero
hidden prefix. For the first $r$ digits neither distance fits. At the
next digit the visible value is $2^r$, where the smaller distance fails
because $T[1]=T[2]$. Now take one more step. A repeated node anywhere
on this path would give a loop. Repeating it would force the same
nonzero hidden prefix to work with arbitrarily long suffixes, exceeding
both allowed distances. [Lean checks this argument](../Examples/SuffixMinimum.lean).

## What the counts mean

These are exact **node** counts for the two explicit certificate formats.
The suffix construction also stores $(r+1)(r+2)/2$ hidden padding digits
if written out separately. The forward proof has $r+5$ nodes in both
cases. The numbers say nothing about the smallest Lean proof. In fact
[ordinary induction](../Examples/Direct.lean#L20) proves the underlying
word property in a few lines, and the proof of the exponential prefix
construction itself fits in a short Lean file because it works symbolically.

Stock Walnut can already use Brzozowski’s strategy for the original
calculation. The choice studied here is independent of that. With
`--projection auto`, the generator found and Lean checked the 51- and
103-node suffix certificates. The large prefix entries at 48 and 100
come from [the theorem](../Examples/Separation.lean#L43).

## Did the program actually find a smallest proof?

At $r=100$ you can check this for [the actual machine returned by
Walnut](../Examples/Shift100.lean#L103). The proof names the 103-node
graph. Lean checks that it works, that no smaller suffix graph can
work for this machine, and that the original question has answer yes.
The minimum concerns the number of nodes, independent of the time
the generator spent finding them.

```sh
lake build Examples.Shift100
lake env lean Tests/Shift100Audit.lean
```

To repeat the search, use the [pinned Walnut version](../README.md#regenerate-the-example-optional).
This also checks that the generated proof matches the saved file.

```sh
lake env python3 scripts/scale.py certificates --walnut ../Walnut --k 100 --optimal
```

At 26, add `--prefix` to check both directions. At 48 or 100 leave it off.
Building the full prefix graph would defeat the point of the experiment.

[What if both directions are expensive?](Factoring.md) ·
[How a change of formula can avoid a large minimal automaton](Scale.md)

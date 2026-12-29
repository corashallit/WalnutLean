# When both reading directions are expensive

Suppose Walnut is asked

```text
Ey (((y=16 | y=32) & T[x]!=T[x+y]) & G[z]=@0)
```

Look at the last test. **It doesn't mention `y`.** We can move it
outside the quantifier, ask the two questions separately, and intersect
their answers.

```text
(Ey ((y=16 | y=32) & T[x]!=T[x+y])) & G[z]=@0
```

How much can that one step matter? We built a family of examples where
both of our proof rules take exponentially many nodes before the move,
and one takes linearly many afterwards.

## What changes

Replace 16 and 32 by $2^r$ and $2^{r+1}$. Read `z` in binary, ignoring
leading zeros. `G[z]=@0` asks whether the $(r+1)$-st bit **after** the
first 1 is zero or missing. For $r=4$, the strings `100000` and `10000`
pass and `100001` fails. A [counter and two terminal states](../Examples/Guard.lean)
suffice to implement `G`.

At $r=48$ we get the following certificate sizes for the inclusion that
has to supply a witness `y`.

| How we ask the question | Nodes |
| --- | ---: |
| Keep the test inside and read prefixes | at least 1,618,192 |
| Keep the test inside and read suffixes | at least 562,949,953,421,312 |
| Move the test outside and read suffixes | 51 in the generated proof |

The first two entries are [theorems about every correct source and
answer machine](../Examples/Factoring.lean#L78). We didn't enumerate
these graphs. There is a [source with at most 2,756 reachable states](../Examples/Factoring.lean#L112)
and an answer with at most 52. The lower bounds still apply after minimization.

The last entry is [a certificate from a real run](../Examples/Guard48Data.lean#L112).
The 51 nodes apply to the smaller projection. The proof also checks
the forward inclusion, the [test on `z`](../Examples/Guard48Data.lean#L121),
the final intersection and the other subexpressions. The largest
machine passed to Lean has 53 states. [This audit](../Examples/Guard48.lean#L46)
connects the bounds to the actual word tables and the answer returned by Walnut.

## Why the two directions fail

* **Prefixes.** Fix `z` to zero. The extra condition always holds.
  Any proof for the combined question [restricts to a proof](../Examples/ProjectionLimits.lean#L24)
  for the [two-distance question](Separation.md), without adding nodes.
  That requires at least $M(r+3)$ nodes, where $M(0)=M(1)=1$, $M(2)=2$
  and $M(n+3)=M(n)+M(n+1)$.
* **Suffixes.** Fix `x` to zero. The answer now depends only on `z`.
  Consider any two different strings of $r+1$ bits. We can put a 1 and
  enough zeros in front of both to make a bit where they differ decide
  the answer. A deterministic reader starting at the right has to
  distinguish all $2^{r+1}$ strings. [Lean proves](../Examples/ProjectionLimits.lean#L75)
  that every successful suffix graph can act as just such a reader.
* **After moving the test.** The [smaller projection](../Examples/Factoring.lean#L26)
  has an $r+3$ node suffix proof. `G` can be read in its easy direction.

These bounds concern the two explicit formats for a **single** projection.
A short Lean proof can reason about a whole family of graphs. In fact
the only logical move needed here is Lean's `exists_and_right`.

## Try it

```sh
lake build Examples.Guard48
lake env lean Tests/FactoringAudit.lean
```

To generate new proofs with [stock Walnut](../README.md#regenerate-the-example-optional),
start with the small example. The second command does only the factored
calculation and compares its proof to the checked-in file.

```sh
lake env python3 scripts/factor.py --walnut ../Walnut --k 4 --compare
lake env python3 scripts/factor.py --walnut ../Walnut --k 48
```

At $r=4$ both original graphs are small enough to build. The generator
found 50 and 127 nodes, then 7 after factoring. We make no claim of
minimality for the first two counts.

For another query, add `--miniscope` to `scripts/generate.py`. It pushes
an existential into a single conjunct when the other doesn't mention
the bound variable. When this changes the formula, named Walnut
definitions keep the pieces separate. A requested `--walnut-strategy Brz`
then applies only to the projections. Reversing `G` while processing
its leading zeros would itself be expensive. The [last two Lean
proofs](../Examples/Guard48Data.lean#L132) restore the original quantifier
scope and the original arithmetic expressions.

This is a deliberately constructed stress test. The rewrite doesn't
fire on the three H8 commands in the paper. It gives a reason to let an
optimizer change the formula, without telling us how often it should.

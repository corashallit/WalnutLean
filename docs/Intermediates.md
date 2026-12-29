# How much of a hard Walnut calculation can we check?

John Nicol and Markus Frohme saved [52 nondeterministic automata](https://github.com/jn1z/OTF_benchmarks/tree/801379b4dbebcca7e52acfec4389f7f16e059dc2/systems/walnut)
from quantifier elimination in Walnut. These are intermediate problems
that a faster determinization algorithm ought to handle. They also make
a useful test for a proof checker. Can we recognize a correct answer
without reproducing the whole search?

**Try the three two-letter inputs.** Each download contains the source
relation, an explicit deterministic answer and a Lean proof that the
answer is equivalent and has the fewest possible states.

| Download | Input states | Forward search in the benchmark | Sets in the proof | Minimum answer |
| --- | ---: | ---: | ---: | ---: |
| [abelcubeinf](../standalone/abelcubeinf.lean.gz) | 4,651 | 2,230,716 | 54 | 21 |
| [noabelcubeinf](../standalone/noabelcubeinf.lean.gz) | 4,651 | 2,230,716 | 45 | 19 |
| [thm5](../standalone/thm5.lean.gz) | 1,790 | 150,420 | 496 | 12 |

For the third file, for example, run these commands with Lean 4.33.1.

```sh
gzip -dc standalone/thm5.lean.gz > /tmp/thm5.lean
lean -j1 /tmp/thm5.lean
```

The theorems `equivalent`, `upper` and `necessary` say that every finite word gets the same
answer, the proposed machine stays within the given number of states,
and **every deterministic recognizer** has at least that many reachable
states. Lean checks the full relations printed in the file. You still
have to match the data with the original [BA files](../benchmarks/intermediates.csv).
The two abelian-cube examples are related. The third is from
[Bell, Lidbetter and Shallit's work on additive number theory](https://arxiv.org/abs/1804.07996).
This verifies one step for each, without proving the link from the
authors' formulas to those inputs.

The forward counts come from `size_sc1` of
[the authors' SC run](https://github.com/jn1z/OTF_benchmarks/blob/801379b4dbebcca7e52acfec4389f7f16e059dc2/data/walnut-2025-12-24-16-19-42/sc.csv).
That run includes preprocessing. The [overview](https://github.com/jn1z/OTF_benchmarks/blob/801379b4dbebcca7e52acfec4389f7f16e059dc2/walnut.md)
gives counts one smaller for the first two. There are also much
better ways to solve these problems than plain forward search.
Small proofs here do not establish a speed advantage over a good solver.

## What happens on the other 49 files?

For a suffix `w` write down all input states from which `w` can be
accepted. The empty suffix gives the final states. Prepending a letter
takes the preimage under that letter. One proof strategy records these
sets and checks the same steps backwards on the proposed answer.

We kept the [prototype's default](../scripts/bulk.py) budget of **1,024
sets**, even for alphabets larger than two. We read the supplied relations
as they stand, keeping the empty set if reached. Two independent programs
agreed on the counts and on the depth at which each incomplete search
first exceeded the budget.

| Search on the supplied NFA | Files completed | Distinct inputs completed |
| --- | ---: | ---: |
| Exact sets after reading prefixes | 0 / 52 | 0 / 44 |
| Exact sets for suffixes | 4 / 52 | 4 / 44 |
| Suffix sets with reuse by union | 13 / 52 | 12 / 44 |

Eight of the files repeat another input byte for byte. The three binary
inputs account for three of the first four successes. The other is
`ost2_test`, a game theory example with 729 letters and 5,916,725
transitions. This is a deliberately hard corpus. Its success rate
doesn't predict the success rate on a new Walnut command.

A proof that insists on storing **exact** suffix sets has to distinguish
different sets. As a check on what this costs, the benchmark reports
the [minimized size of the reverse language](https://github.com/jn1z/OTF_benchmarks/blob/801379b4dbebcca7e52acfec4389f7f16e059dc2/data/walnut-2025-12-24-16-19-42/brz-otf.csv)
for 46 files. In 24 it has at most 1,024 states. **Twenty of those 24**
nevertheless run over budget with exact sets. One can have different
sets that behave the same in all left contexts. This count says nothing
about the shortest proof in Lean or even the [pruned witnesses](../WalnutLean/Suffix.lean)
used in other parts of this project.

## An alternative to remembering every set

Suppose we have already kept two sets of states, `B` and `C`. The
next preimage is exactly their union. Keep pointers to both. We can
do this because taking another preimage distributes over union.

```text
pre(a, B ∪ C) = pre(a, B) ∪ pre(a, C)
```

This is useful even when the three sets represent **three different
languages**. It changes what a proof can express. It also gives us
a way to compute the deterministic machine directly.

* Each retained set gets one bit. After reading a prefix the bit says
  whether some run can end in that set.
* To update the bit for a set, take the OR of the bits named in its
  preimage for that letter. The bit for the original set of final states
  gives the answer.
* Each retained set came from an actual suffix. If two reachable vectors
  differ at that bit, appending that suffix distinguishes them. This
  explains why no further minimization is needed.

[Lean proves these statements for any alphabet](../WalnutLean/UnionBasis.lean).
The [executable check](../WalnutLean/UnionCheck.lean) tests the equations
against both the original relation and a candidate deterministic table.
It can accept a proof of equivalence without checking minimality.

## Where does the extra freedom help?

| Example | Letters | Exact suffix sets | Published minimum for the reverse language | Retained sets | Pointers | Answer states |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Overlap-free words, `agrees` | 72 | >1,024 | 87 | 956 | 371,610 | 122 |
| Circular exponents, `crep_1` | 32 | >1,024 | 3,893 | 724 | 185,727 | 714 |
| Circular exponents, `crep_2` | 32 | >1,024 | 1,662 | 645 | 104,465 | 325 |
| Circular exponents, `prcrep3` | 32 | >1,024 | 2,454 | 997 | 159,327 | 1,308 |
| Toeplitz words, `toeplitz` | 1,323 | >1,024 | 629 | 616 | 2,436,980 | 432 |
| Tribonacci word, `trib4` | 4 | >1,024 | 13 | >1,024 | — | 13 |

The three circular-exponent cases stand out. Even minimizing the
reverse automaton would leave more than 1,024 states, yet a list
of unions fits. A fourth related input, `prcrep2`, still goes over.
So do all the `test0001` through `test0110` examples from the work on
power-free binary morphisms. In the opposite direction, `trib4` has
a tiny answer and even a tiny *reverse* answer. This search misses both.

The [reconstructed answer sizes](../benchmarks/bases.jsonl) agree
with the published sizes on all 13 completed files. A matching count
alone cannot prove language equality. The 616 sets for `toeplitz`
require over two million references. A useful comparison needs to
charge for these and for checking each equation.

[Reproduce the searches and Lean proofs](../benchmarks/Intermediates.md) ·
[Original benchmark and sources](https://github.com/jn1z/OTF_benchmarks/tree/801379b4dbebcca7e52acfec4389f7f16e059dc2)

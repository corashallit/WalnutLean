# What can you prove with a one-state answer?

Take an example from [Bell, Lidbetter and Shallit](https://arxiv.org/abs/1804.07996).
Can you write every natural number as a sum of at most two numbers
that have **more ones than zeros** in binary? For instance,
`10 = 7 + 3` works, since the summands are `111` and `11`.

Counting ones against zeros takes an unbounded counter. The authors
pick a smaller set that a five-state machine can recognize. Call it
`LT`. A positive member starts with `1` and continues with any number
of blocks from `1`, `10` and `01`. Each block preserves or increases
the initial surplus of one. Allow zero for an unused summand.

Here is the command in [their worksheet](https://cs.uwaterloo.ca/~shallit/Papers/thm9.txt).

```text
eval lt "E x,y (n=x+y)&(LT[x]=@1)&(LT[y]=@1)":
```

Walnut returns a single accepting state with two loops. The smaller
set already suffices. What does a Lean user get?

```lean
theorem query (n : Nat) :
    ∃ x : Nat, ∃ y : Nat, (n = x + y ∧ wordLT.get (x) = 1) ∧ wordLT.get (y) = 1
```

WalnutLean [generates this theorem and its proof](../Examples/SumData.lean).
We then [prove a fact about the five-state table](../Examples/Sumsets.lean)
by assigning a lower bound on the digit surplus to each live state.
Lean checks the bound on every transition. The result is a theorem
a number theorist can use without mentioning an automaton.

```lean
theorem moreOnes (n : Nat) : two (fun i => i = 0 ∨ 0 < excess i) n
```

Here `two P n` means that `n = x + y` for some `x` and `y` satisfying
`P`. [`excess`](../Examples/DigitSums.lean) counts ones minus zeros
in the binary expansion without leading zeros. Zero has the empty
expansion. Two summands really are needed for `2`, whose expansion
`10` has no surplus.

## Four calculations from the same paper

The [single Lean file](../standalone/Sums.lean) checks the following
statements. The numbering is from the preprint. Each link in the first
column goes to the corresponding Walnut worksheet.

| Worksheet | What the Lean proof establishes | Theorem |
| --- | --- | --- |
| [GE](https://cs.uwaterloo.ca/~shallit/Papers/thm2.txt) | At most three summands with at least as many zeros as ones suffice exactly outside `1, 3, 5, 7`. | 1 |
| [OV](https://cs.uwaterloo.ca/~shallit/Papers/thm7.txt) | No `2^(2k+3) − 1` is a sum of at most two numbers with equal digit counts. These witnesses are unbounded. | 7 |
| [LT](https://cs.uwaterloo.ca/~shallit/Papers/thm9.txt) | Two summands with more ones than zeros suffice and the bound is optimal. | 8 |
| [TB](https://cs.uwaterloo.ca/~shallit/Papers/thm15.txt) | Among even numbers the exact exceptions to three totally balanced summands are `8, 18, 28, 38, 40, 82, 166`. | 14, first part |

For `OV` the containment goes the other way. The table accepts a
*larger* set containing every number with equal digit counts. The
answer machine recognizes failures even for that larger set. A short
induction shows that `111` followed by any number of pairs `11` always
ends in an accepting state.

A totally balanced word has equal digit counts and no prefix with
more zeros than ones. Think of `1` as an opening parenthesis. In `TB`
we track the current nesting depth. Dropping the last `k` digits by
dividing by `2^k` lets us talk about every prefix. The answer describes
`n` such that **`2*n`** is a sum. We check that the machine accepts
every `n` from 84 onward, then check all smaller cases. To rule out
other representations of the seven exceptions we also check all
possible *totally balanced* summands through 166. A failure with the
smaller regular set alone would leave that question open.

## Try it

With Lean 4.33.1, run `lean -j1 standalone/Sums.lean`. Allow several
minutes. Or build the modules and print the axiom report.

```sh
lake build Examples.Sumsets
lake env lean Tests/SumsAudit.lean
```

We tried all six sumset worksheets from this paper in our survey.
The [six tables](../benchmarks/sumsets.jsonl) reproduced the archived
answers state for state after adding a rejecting sink for missing
transitions in `OV`. This example uses **every export that checked in
the initial three-minute trial**. It omits [QQ](https://cs.uwaterloo.ca/~shallit/Papers/thm5.txt)
and [GT](https://cs.uwaterloo.ca/~shallit/Papers/thm12.txt), which timed out.
Matching an archived answer and verifying its mathematical meaning
are separate tests.

To regenerate, use the [pinned stock Walnut](../README.md#regenerate-the-example-optional).
The first command downloads the files in the frozen manifest and checks
their hashes. The second extracts data from the worksheets and regenerates
the four proofs. It checks the archived answer of each of the six against
the recorded fingerprint from [the survey](../benchmarks/papers.jsonl).

```sh
mkdir -p build
python3 scripts/papers.py build/catalogue --fetch
python3 scripts/sumsets.py build/catalogue --walnut ../Walnut -o build/SumData.lean
cmp build/SumData.lean Examples/SumData.lean
python3 scripts/bundle.py sums -o build/Sums.lean
cmp build/Sums.lean standalone/Sums.lean
```

# WalnutLean

[Walnut](https://github.com/Walnut-Theorem-Prover/Walnut) finds and minimizes
automata. Lean 4 checks the resulting proof all the way to a theorem about
natural numbers. This research prototype uses only Lean's standard library.
It is independent of the Walnut project and was developed with OpenAI Codex,
an AI agent.

## Examples

* [From Walnut’s FALSE to a Lean theorem](docs/H8.md) takes a one-line Walnut
  command from a paper and shows what a Lean user gets back. Try the
  [single file](standalone/Claim0.lean) or [all three commands](docs/H8-replay.md).
* [Thue–Morse has no overlaps](Examples/Overlap.lean) is a smaller example.
* [Where H8 repetitions begin](docs/H8-locations.md) gives an exact classification of
  periods and positions extending Proposition 6 of Cora and Jeffrey Shallit's
  [paper](https://arxiv.org/abs/2612.10148). This larger example has its own
  build target. An optional bridge checks it against the original Lean supplement.
* [Uniform recurrence](Examples/Recurrence.lean) gives a linear bound for
  every Thue–Morse factor, including the empty one. It implies the
  [second MO 452473 lemma](https://github.com/lefttosolve2/open-math-agents/blob/f537c7366455f001640139997240a251744a4a48/proofs/mo-452473.lean#L202-L228).
* [Successor](Examples/Successor.lean) contrasts a true sentence, its false
  converse and a verified counterexample at zero.

## Thue–Morse has no overlaps

Can two copies of a block of length `p > 0` agree **and** repeat the
first letter once more? Look for an occurrence in the Thue–Morse word:

```text
(p>=1) & ~Ex (T[x]!=T[x+p] & i<=x & x<=i+p)
```

The last inequality includes the endpoint. Changing it to `x<i+p`
asks about squares, which do occur. The query above has no solutions.

[Read the theorem and proof](Examples/Overlap.lean) ·
[Inspect the generated certificates](Examples/OverlapData.lean) ·
[See the corresponding hand proof](https://github.com/lefttosolve2/open-math-agents/blob/f537c7366455f001640139997240a251744a4a48/proofs/mo-452473.lean#L116-L164)

```lean
theorem tm_overlap (p : Nat) (hp : 0 < p) (m : Nat) :
    ¬ ∀ i : Nat, i ≤ p → thueMorse (m + i) = thueMorse (m + p + i)
```

Here `thueMorse` is defined recursively by binary digit parity. The short
proof identifies the two-state word automaton with that definition, then
uses the generated result for the indicated start and period. The comparison
is with one lemma of MO 452473. The surrounding subshift results are separate.

### Replay

With [elan](https://github.com/leanprover/elan) installed:

```sh
git clone https://github.com/corashallit/WalnutLean
cd WalnutLean
lake build
lake env lean Tests/Audit.lean
```

Run `lake env python3 scripts/test.py` to test the generator and check that
a damaged transition, a bad witness, omitted padding and a false result
each fail in Lean. This optional test needs Python.
With a built Walnut checkout you can also run
`WALNUT_HOME=../Walnut lake env python3 scripts/test.py` to check inputs
against stock Walnut.

The toolchain is pinned. The audit should list only `propext`,
`Classical.choice` and `Quot.sound`. Replay needs neither Java nor Python.
There is no call to an external solver during the build.

### A second word proof

```text
Es ((k<=s & s<=k+9*l) & ~Ei (T[x+i]!=T[s+i] & i<l))
```

For every start `x`, length `l` and search position `k`, a copy starts
between `k` and `k + 9*l` inclusive. Both examples use the
[same proof](Examples/ThueMorse.lean) that the machine counts the parity
of the binary digits. The query and Lean wrapper are short. The generated
certificate and its checking cost must also be counted.

### How it works

* Walnut returns a machine for each subformula. An untrusted Python program
  supplies finite certificates relating machines to their inputs.
* For arithmetic and word comparisons Lean proves the meaning of reference
  machines. For Boolean operations it checks a relation containing the initial
  pair and closed under all columns of digits.
* For an existential quantifier Lean checks both inclusions. One direction
  forgets a track. The other proves enough hidden paths exist to explain every
  accepting run. [A tiny example](Examples/Padding.lean) shows why the hidden
  witness may need more digits than any visible input.
* The checker proves statements about **all** finite inputs using induction.
  `decide +kernel` discharges finite checks. The final Lean type is what is
  guaranteed. Review it, especially the word definition and the quantifiers.
  A parser bug could otherwise give a valid proof of the wrong proposition.

### Regenerate the example (optional)

Tested with Python 3.12 (standard library), JDK 21 and
[Walnut at d2ab350](https://github.com/Walnut-Theorem-Prover/Walnut/commit/d2ab35037b6b820209bea265c76bb4bf628974f0).
From this directory with a sibling checkout of that revision:

```sh
(cd ../Walnut && ./mvnw -Pfat-jar -Dmaven.test.skip=true package)
python3 scripts/generate.py --walnut ../Walnut --word T \
  --namespace Examples.OverlapData \
  '(p>=1) & ~Ex (T[x]!=T[x+p] & i<=x & x<=i+p)' -o /tmp/OverlapData.lean
diff -u Examples/OverlapData.lean /tmp/OverlapData.lean
lake env lean /tmp/OverlapData.lean
```

Add `--standalone` to write a proof that needs only `import Std`.
Add `--keep build/trace` to inspect the actual commands and Walnut output.
Pass `--word NAME=PATH` for a local word automaton. This is a small fragment
of Walnut syntax over `msd_2`. Pass a predicate or use `--command FILE` for
one named `def`. Use lower-case variables, decimal naturals,
addition, positive integer coefficients such as `9*l`, comparisons, equality
or inequality of two letters of the same word, `~`, `&`, `|`, `=>`, `E` and `A`.
Subtraction is limited to strict upper bounds such as `u<i+n-3`.
As in Walnut, `&` and `|` have equal precedence, binary connectives associate
to the left, and a quantifier extends to the end of its enclosing expression.
The public theorem is `query`
for a constant result and `query_spec` for a machine describing the set of
solutions. The generator currently targets complete
DFAOs with natural outputs and a leading-zero loop.

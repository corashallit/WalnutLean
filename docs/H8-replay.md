# Reproduce the H8 example

[The walkthrough](H8.md) uses the first command in §3.5. Each row links
the original input to the theorem Lean checks.

| Walnut command | Answer | Generated proof |
| --- | --- | --- |
| [claim0](../Examples/claim0.wal) | `FALSE` | [Claim0.query](../Examples/Claim0.lean#L178) |
| [claim1](../Examples/claim1.wal) | `FALSE` | [Claim1.query](../Examples/Claim1.lean#L180) |
| [claim2](../Examples/claim2.wal) | `TRUE` | [Claim2.query](../Examples/Claim2.lean#L204) |

## Check the saved proof

From the root of this repository, use the pinned Lean toolchain.

```sh
lake build Examples.UseClaim0
lake env lean Tests/Claim0Audit.lean
```

This checks the generated proof and a small use of it, with no Java,
Python or network access during replay. The audit reports the three
standard Lean axioms for both theorems.

## Give someone a single file

The [download](../standalone/Claim0.lean) contains the checker, the proof
and a short example of using it. You can make the same file locally.

```sh
mkdir -p build
python3 scripts/bundle.py claim0 -o build/Claim0Standalone.lean
diff -u standalone/Claim0.lean build/Claim0Standalone.lean
lean build/Claim0Standalone.lean
```

We checked this file on both Lean 4.19.0 and 4.33.1.

## Regenerate the proofs with Walnut

Use Python 3.12 and a [built copy of stock Walnut](../README.md#regenerate-the-example-optional)
alongside this checkout. For just the square test, use `for n in 0; do`.

```sh
mkdir -p build
curl -fL https://cs.uwaterloo.ca/~shallit/Papers/H8.txt -o build/H8.txt
for n in 0 1 2; do
  python3 scripts/generate.py --walnut ../Walnut --word H8=build/H8.txt \
    --command "Examples/claim$n.wal" --namespace "Examples.Claim$n" \
    --keep "build/claim$n-trace" -o "build/Claim$n.lean" || break
  diff -u "Examples/Claim$n.lean" "build/Claim$n.lean" || break
done
```

Open `build/claim0-trace/commands.txt` to see the 14 intermediate predicates
and the original query. Their machines are in `build/claim0-trace/Result/`.
For example, compare `m9.txt` and `m10.txt`. The latter is the projection
of the former after eliminating the mismatch position.

For your own queries, add `--standalone` to `generate.py` to include the
checker in the output. This works with a new query directly, without first
adding an example to this repository.

## Check all of Proposition 6

[This short proof](../Examples/Proposition6.lean) uses the three results
together. Lean also checks that the three runs used the same word.

```sh
lake build Examples.Proposition6
lake env lean Tests/Proposition6Audit.lean
mkdir -p build
python3 scripts/bundle.py prop6 -o build/Proposition6.lean
```

The last command makes a single file you can pass along.

## What the proof covers

The generator parses the input and introduces intermediate predicates.
Walnut supplies the machines. Python builds tables of witnesses. Both
programs can be left out when replaying the result. A human should still
compare the final Lean statement with the intended question.

Here `wordH8` refers to the automaton supplied in `H8.txt`. To check that
it really computes the paper’s `Hankel.a`, download the authors’ supplement
and run the [short proof in their notation](../Integration/Claim0.lean).

```sh
mkdir -p build
curl -fL https://cs.uwaterloo.ca/~shallit/Papers/HankelEight.zip -o build/HankelEight.zip
python3 scripts/bridge.py build/HankelEight.zip --claim0
```

Use `--prop6` instead of `--claim0` for [all three results](../Integration/Proposition6.lean).

The script checks the hashes of `Construction.lean` and `Auto8.lean`.
It uses their proof that the automaton computes the sequence. It imports
none of their results on repetitions. Lean 4.33.1 needs two small changes
to `simp` proofs in a temporary copy. With the paper’s original toolchain
installed, you can check both files unchanged.

```sh
ELAN_TOOLCHAIN=leanprover/lean4:v4.19.0 python3 scripts/bridge.py build/HankelEight.zip --claim0
```

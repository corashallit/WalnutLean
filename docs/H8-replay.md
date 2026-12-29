# Reproduce the H8 example

[The walkthrough](H8.md) uses one ordinary Walnut command.
[Examples/claim0.wal](../Examples/claim0.wal) contains exactly the line from
the paper. You can paste it into Walnut or give the file to WalnutLean.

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

The following command puts the checker, the proof and a short example of
using it together in one file. The recipient only needs Lean.

```sh
python3 scripts/bundle.py claim0 -o Claim0Standalone.lean
lean Claim0Standalone.lean
```

We checked this file on both Lean 4.19.0 and 4.33.1.

## Make it again

Use Python 3.12 and a [built copy of stock Walnut](../README.md#regenerate-the-example-optional)
alongside this checkout. The word can live anywhere.

```sh
mkdir -p build
curl -fL https://cs.uwaterloo.ca/~shallit/Papers/H8.txt -o build/H8.txt
python3 scripts/generate.py --walnut ../Walnut --word H8=build/H8.txt \
  --command Examples/claim0.wal --namespace Examples.Claim0 \
  --keep build/claim0-trace -o build/Claim0.lean
diff -u Examples/Claim0.lean build/Claim0.lean
lake env lean build/Claim0.lean
```

Open `build/claim0-trace/commands.txt` to see the 15 intermediate predicates
we gave Walnut. Their machines are in `build/claim0-trace/Result/`.
For example, compare `m9.txt` and `m10.txt`. The latter is the projection
of the former after eliminating the mismatch position.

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

The script checks the hashes of `Construction.lean` and `Auto8.lean`.
It uses their proof that the automaton computes the sequence. It imports
none of their results on repetitions. Lean 4.33.1 needs two small changes
to `simp` proofs in a temporary copy. With the paper’s original toolchain
installed, you can check both files unchanged.

```sh
ELAN_TOOLCHAIN=leanprover/lean4:v4.19.0 python3 scripts/bridge.py build/HankelEight.zip --claim0
```

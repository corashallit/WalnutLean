# Reproducing the intermediate-automaton study

[Findings and example downloads](../docs/Intermediates.md) ·
[Original paper, section 5.2](https://arxiv.org/abs/2505.10319v2)

Use the pinned Lean toolchain, Python 3.12 with NumPy and a C++17 compiler.
The input is [John Nicol and Markus Frohme's public benchmark](https://github.com/jn1z/OTF_benchmarks/tree/801379b4dbebcca7e52acfec4389f7f16e059dc2).
The generated files include their MIT license. No Java build or original
benchmark scripts are needed. All commands below start in WalnutLean.

```sh
git clone https://github.com/jn1z/OTF_benchmarks ../OTF_benchmarks
git -C ../OTF_benchmarks checkout --detach 801379b4dbebcca7e52acfec4389f7f16e059dc2
lake build
lake env lean Tests/IntermediatesAudit.lean
lake env python3 scripts/test_nfa.py
mkdir -p build
```

## Counting sets

```sh
python3 scripts/intermediates.py ../OTF_benchmarks > build/intermediates.csv
cmp build/intermediates.csv benchmarks/intermediates.csv
c++ -O2 -std=c++17 scripts/unions.cpp -o build/unions
export LC_ALL=C
build/unions ../OTF_benchmarks/systems/walnut/*.ba > build/unions.csv
cmp build/unions.csv benchmarks/unions.csv
python3 scripts/basis_study.py ../OTF_benchmarks > build/bases.jsonl
cmp build/bases.jsonl benchmarks/bases.jsonl
```

* [intermediates.csv](intermediates.csv) has the SHA-256 of each BA
  file and the two exact counts. Read the first line as the single
  initial state. Lines `a,p->q` denote transitions. The trailing integers
  are the accepting states. Letters are the distinct labels in numeric
  order. No accepting-path trim, padding closure, simulation or quotient
  is performed. Retain the empty set if reached. A count of 1,025 means
  **at least** 1,025. A nonempty `_cut` gives the length of the word
  that crossed the budget in breadth-first order.
* The two published sizes in the same file are `size_sc1_min` and
  `size_sc2_min` of the dated [Brz-OTF log](https://github.com/jn1z/OTF_benchmarks/blob/801379b4dbebcca7e52acfec4389f7f16e059dc2/data/walnut-2025-12-24-16-19-42/brz-otf.csv).
  See [the Java code](https://github.com/jn1z/OTF_benchmarks/blob/801379b4dbebcca7e52acfec4389f7f16e059dc2/src/main/java/OTF_benchmark/BenchmarkOTFBrz.java#L151-L167)
  for the two minimizations. A blank is missing data in that run. The
  benchmark is a source of comparison numbers, never a premise in Lean.
* [unions.csv](unions.csv) uses an independent parser and set traversal.
  Here zero means no cutoff. Start with the set of final states. Visit
  sets in discovery order and letters in numeric order. For each
  preimage `X`, reuse a known representation if available. Otherwise
  scan retained subsets of `X` in order, taking each if it contributes
  at least one new element. If their union falls short, retain `X`.
  The empty set costs zero pointers. Never remove an earlier set.
  `basis_cut` concerns **this algorithm**, with no lower bound for a
  different order or strategy. A completed basis never holds more
  sets than the exact graph because every retained set is reachable.
* For each completed search, `processed` counts one edge per set and
  letter. `joins` counts edges with at least two references. `refs` is
  the sum of the lengths of all lists of referenced sets, `widest`
  their maximum. For incomplete searches these fields cover only the
  processed edges before the cutoff. They measure one sparse representation.
  The executable Lean check uses a transposed bit matrix.
* [bases.jsonl](bases.jsonl) is a second construction of every completed
  basis. It compares input hashes, counts and reference costs against
  the earlier passes, and constructs the answer from the union equations.
  `max_length` is the longest retained suffix. `sha256` identifies the
  output bits and transition rows serialized by `table_hash` in
  [basis_study.py](../scripts/basis_study.py). It is independent of any
  particular Lean representation.

## Checking the binary inputs

```sh
python3 scripts/nfa_study.py ../OTF_benchmarks --standalone > build/nfa.jsonl
cmp build/nfa.jsonl benchmarks/nfa.jsonl
for src in build/nfa/*.lean; do
  gzip -dc "standalone/$(basename "$src").gz" | cmp - "$src"
  lean -j1 -DautoImplicit=false -DwarningAsError=true "$src"
done
```

The [exporter](../scripts/nfa_study.py) reads the three binary inputs
with a separate BA parser. It determinizes the reverse and reverses
again. It supplies both a forward transition table and an exact reverse
graph. Each column of the source lists one possible target per state
and a mask of where that edge exists. Repeated edges are harmless.
[The Lean proof](../WalnutLean/NFA.lean) uses ordinary finite-word
semantics with no special convention for initial zeros. Routes, graph
edges and separating words are proof data. The meaning of the input
comes from the columns, initial state and final mask.

For every pair of answer states the exporter gives prefixes and a
common suffix that separates them. Lean checks this finite test and
derives a lower bound for every deterministic recognizer, with any
state type. See [the export sizes and hashes](nfa.jsonl).

## Checking unions

```sh
python3 scripts/union_trials.py ../OTF_benchmarks --generate > build/export-union.jsonl
python3 scripts/union_trials.py ../OTF_benchmarks --check > build/check-union.jsonl
```

The exporter considers all completed searches in file order and skips
byte-identical duplicates. `--generate` writes standalone Lean files.
`--check` starts a fresh `lean -j1 -M5000` process per distinct input,
gives it 900 seconds, and checks the axiom report. These limits apply
to checking the complete file, including the library source. `-M` is
Lean's memory option and should not be interpreted as a bound on RSS.

In the [checker](../WalnutLean/UnionCheck.lean), input states are
numbered as in the BA file. Each outgoing edge is a packed integer
`a * n + q` for letter index `a`, state count `n` and destination `q`.
The deterministic table stores just destinations in letter order.
A row of `sourceBits` or `targetBits` has one bit per retained set.
A column of the union rules is stored as a single integer covering all
letters. For each state we check two ways of computing its next rows.
One takes the OR of successor rows in the supplied relation. The other
uses the union rules. Both initial rows must agree and bit zero must
be the acceptance bit. [The correctness theorem](../WalnutLean/UnionBasis.lean)
explains why these checks suffice for all words. The executable test
establishes language equality. The sufficient condition for minimality
in `Basis.residuals` is separate.

All input conversion, indexing and file hashes are outside Lean. The
conclusions refer to the data embedded in the files. The tests compare
both constructions with explicit forward exploration on every binary
two-state NFA with start zero. They also try altered starts, outputs,
union equations and missing distinguishing words.

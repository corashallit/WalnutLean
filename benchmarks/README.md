# Reproducing the comparisons

[What these numbers mean](../docs/Benchmarks.md) ·
[Large tables](../docs/Bulk.md)

Run `python3 scripts/results.py` from the repository root to summarize
the saved observations. Only the Python standard library is needed for
that step. A JSONL file contains one observation per line. Time is in
seconds, except explicit millisecond fields. Peak RSS is in MiB for the
measured process. A check with a prebuilt library includes reading imports
and elaborating the data and proofs in the trial file. A kernel replay
rechecks the compiled declarations of that module with its imports
already available.

The trials ran on shared Linux x86-64 hardware with a four-CPU quota
and 16 GiB memory, Python 3.12, Java 21, and Lean 4.33.1 except as noted.
Process start, filesystem cache, competing jobs and heap layout affect
times. Treat small differences as noise. There is no timing of human
authorship, model tokens or adoption here.

## Setup

Use [the pinned stock Walnut](../docs/Guide.md#regenerate-the-example-optional)
at `88536d23c71cda7062a3e9b3abf36e21d05d9313`, built as a sibling
checkout at `../Walnut`. For H8, use the two original files below.

```sh
lake build
mkdir -p build
curl -fsSL https://cs.uwaterloo.ca/~shallit/Papers/H8.txt -o build/H8.txt
curl -fsSL https://cs.uwaterloo.ca/~shallit/Papers/HankelEight.zip -o build/HankelEight.zip
```

## Published worksheets

The [manifest](papers.sha256) freezes 89 distinct text files linked in
[Jeffrey Shallit's bibliography](https://cs.uwaterloo.ca/~shallit/walnut-papers.html).
We used direct links to simple .txt filenames at the same level or under
`Papers/`. The index itself is recorded for provenance. This sample leaves
out archives, external repositories and commands printed only in a paper.
The scripts read data from the downloaded files. They never run the files
as programs.

[Coverage](coverage.csv) counts line-initial `def` and `eval` headers in
36 files. It includes repeated commands in logs. The 887 occurrences
have 800 distinct bodies after collapsing whitespace. Of 40 occurrences
accepted in isolation, 30 have distinct bodies. The other ten repeat
four sumset commands and two shared arithmetic definitions. Of 735
occurrences using named calls, [the inlining probe](../scripts/paper_chains.py)
could express 29 using earlier definitions in the same file. It keeps
identical calls separate across files because the referenced definitions
can change. The `loose` and `with_reg` columns are syntax estimates only.
No dummy predicates enter a proof.

[Isolated trials](papers.jsonl) use automatic projection direction
throughout. When direct letter comparison changes the expression, we
record both forms, `auto` and `carry`. Otherwise one run is labeled
`both`. The [29 calls](chains.jsonl) use `carry` and expand the definitions,
renaming bound variables. Walnut gets the original named predicate at
the root. Lean checks its answer against the expanded statement. The
[summary](../docs/Benchmarks.md#when-does-a-calculation-fit) always
selects `both`, `carry` or `inline`, one record per question. The source
of each word table is in [word](../scripts/paper_trials.py). In particular,
we used the archived P for the paperfolding worksheet and the pinned
stock P for circular exponents.

Each trial runs a fresh batch of Walnut commands, including subformulas,
with a 2 GiB Java heap. The certificate generator has a 3 GiB address
space limit during rendering. Lean runs with `-j1 -M3000`, a prebuilt
library and an axiom audit. The 180 seconds cover all stages together.
Two workers per batch ran on the shared host. Of the 30 timeouts under
the fixed policy, three were still in Walnut, eleven were generating
certificates and sixteen were checking Lean. A timeout identifies where
the process stopped. It gives no lower bound on that stage alone.

```sh
mkdir -p build
python3 scripts/papers.py build/catalogue --fetch > build/coverage.csv
cmp build/coverage.csv benchmarks/coverage.csv
python3 scripts/test_papers.py
lake env python3 scripts/paper_trials.py build/catalogue --walnut ../Walnut --jobs 2 > build/papers.jsonl
lake env python3 scripts/paper_trials.py build/catalogue --walnut ../Walnut --jobs 2 --chains > build/chains.jsonl
```

The [partial retry log](retries.jsonl) contains the first ten records
from the isolated queue and six from the named queue. These are the
completed records available when the study stopped. The only change
was `--timeout 900 --retry build/papers.jsonl`, or the corresponding
`build/chains.jsonl` with `--chains`. The longer queue was incomplete.
We use it only to show that some timeouts can turn into proofs.

## Direct Lean controls

* [Shifts](controls/shifts.jsonl) includes fixed distance and full characterization,
  with and without the local checker built. Both direct versions import only `Std`.
* [H8](controls/h8.jsonl) uses Lean 4.19.0 to match the released supplement.
  [The script](../scripts/h8_compare.py) builds the common construction, its
  automaton correspondence and the library before timing. For the direct
  comparison it includes the original `Reps8.lean` proof plus the adapter
  for period six and unboundedness. The generated proofs import `Auto8`
  but cannot use `Reps8`. All three check `Integration.proposition6`
  at the paper's own `Hankel.a`. Set `LEAN19` to the Lean 4.19.0 binary.
* [MO 452473](controls/mo.jsonl) needs Mathlib v4.33.1. The
  [script](../scripts/compare.py) checks the hashes of the two files
  from [the source revision](https://github.com/lefttosolve2/open-math-agents/tree/f537c7366455f001640139997240a251744a4a48).
  It inlines the actual goal instead of importing a placeholder. It uses
  the same reduced set of Mathlib imports in all three files (see
  `IMPORTS` and `FULL_IMPORTS`). Lines 93–164 and 202–229 in the proof
  are the replaced regions. The parity lemmas later used directly are
  retained. The first row counts nonblank lines, including the shared
  sequence bridge once and excluding import/namespace scaffolding from
  the replacement argument. The remaining rows measure the entire file.
  The log retains the JSON output only. Set `MATHLIB_PATH` to the
  absolute colon-separated `LEAN_PATH` from a built Mathlib checkout.
* [Replay](controls/replay.jsonl) records an additional single compile
  with `-o` and three `leanchecker` runs per file. The scripts audit
  the theorem's axioms. The extra compile isn't part of the three source
  timings.

```sh
lake env python3 scripts/scale.py controls --runs 3
lake env python3 scripts/recheck.py build/scale/shift26_{direct,package,single}.lean
lake env python3 scripts/recheck.py build/scale/characterize_{direct,package,single}.lean
python3 scripts/h8_compare.py build/HankelEight.zip --lean "$LEAN19" \
  --walnut ../Walnut --h8 build/H8.txt --carry --runs 3
LEAN_PATH="$MATHLIB_PATH" python3 scripts/compare.py --fetch --case full --carry ../Walnut --runs 3
LEAN_PATH="$MATHLIB_PATH" python3 scripts/recheck.py build/compare/full_{hand,package,single}.lean
```

## Vary one proof decision

[Stock integration suite](https://github.com/Walnut-Theorem-Prover/Walnut/blob/88536d23c71cda7062a3e9b3abf36e21d05d9313/src/test/java/Main/IntegrationTest.java)
means literal single-line `L.add` commands matched by
[the filter](../scripts/suite.py). The 463 outside the grammar and 41
without words stay in the denominator. A `same` record means the exported
Lean source was byte-for-byte identical. An edge is one graph node and
one complete input column. This counts neither all hidden-state visits
nor kernel reductions. In the projection fields, a negative count denotes
reverse reading. The choice of direction may vary within one proof.

* [Direction](operations/suite-direction.jsonl) compares `prefix` with
  `auto` on the same trace. One run per distinct export. Count only those
  two labels for the comparison.
* [Carry](operations/suite-carry.jsonl) keeps `auto` on each side,
  comparing ordinary arithmetic with direct letter comparisons. This
  changes the intermediate formulas. The script requires equal original
  predicates and equal root tables and alternates timing order.
  [Group membership](../scripts/results.py) is by test identifier.
* [Separate queries](operations/queries.jsonl) includes counterexamples,
  recurrence, windows, H8 and two additional runs of the first H8 claim.
  The subset count comes from a separate Python enumeration including
  rejecting sinks. It is outside the measured Lean process.

```sh
lake env python3 scripts/suite.py --walnut ../Walnut
lake env python3 scripts/suite.py --walnut ../Walnut --carry --runs 3
lake env python3 scripts/benchmark.py --walnut ../Walnut --h8 build/H8.txt \
  --projection prefix --projection auto
lake env python3 scripts/benchmark.py --walnut ../Walnut --h8 build/H8.txt \
  --case Claim0 --projection auto --projection prefix --skip-count --runs 2
```

## Search and certificates on the shift family

The [solver trials](operations/walnut.jsonl) run a single Walnut command
per process. `SC` means subset construction and `Brz` means Brzozowski.
The [certificate trials](operations/direction.jsonl) ask for a batch of
tables for the subformulas, then vary the proof on the same trace. At
exponent 26 use `--runs 3`. For larger exponents, [use the proved bounds](../docs/Separation.md)
instead of enumerating the prefix graphs. The stock `SC` trial at
26 took about an hour.

```sh
for k in 4 12 20 23 26; do
  for method in Brz SC; do
    python3 scripts/scale.py solve --walnut ../Walnut --k "$k" --strategy "$method" --timeout 18000
  done
  runs=1
  if [ "$k" = 26 ]; then runs=3; fi
  lake env python3 scripts/scale.py certificates --walnut ../Walnut --prefix --k "$k" --runs "$runs"
done
```

The [separate experiment](operations/subset-index.jsonl) uses
[an experimental build](https://github.com/corashallit/Walnut/commit/60a4770839de5291c669bf0d2dc9eaa86a3b4778)
based on a newer Walnut revision, with the same `SC` command at
12, 20, 23 and 26. Java's usual set hash sums the element IDs.
For subsets of 0 through 29 the sum has at most 436 values. Mixing IDs
before summing can reduce hash collisions without changing equality.
The run at 26 still reached 1,346,269 subsets. Because the revisions
differ, the ratio of the two `SC` times cannot isolate that change.
[The large-table study](../docs/Bulk.md#original-table-provenance)
records a separate same-base comparison and instructions for its data.

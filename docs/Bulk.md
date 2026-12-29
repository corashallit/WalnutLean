# When the million states survive minimization

Suppose a coauthor hands you a 46 MB Walnut table. It tells you where the
Thue–Morse word differs from itself shifted by $2^{28}$.

```text
def probe "T[x]!=T[x+268435456]":
```

Can you check the table against that line and then use it in Lean?
[Download this proof](https://raw.githubusercontent.com/corashallit/WalnutLean/main/standalone/Million.lean.gz).
It includes every transition and final bit. From a checkout, with Lean 4.33.1,

```sh
gzip -dc standalone/Million.lean.gz > /tmp/Million.lean
lean -j1 /tmp/Million.lean
```

The download is 128,452 bytes because these rows are very regular. It
expands to 20.8 MB of Lean source. In one run it took 85 s and 3.2 GiB
of peak memory to check, including the checker itself. The only axiom
dependencies reported were `propext`, `Quot.sound` and `Classical.choice`.

In `Examples.Bulk28`, `recognizes` identifies the language using digit
parity. `upper` bounds every reachable state by the table size.
`necessary` proves that **any** deterministic machine reading the bits
most significant first for this question needs at least 1,346,269 reachable
states. And `minimum_graph` says that 33 nodes suffice for the final
projection check and are optimal **for this proof rule**.

## What the 33 nodes buy

First check a small machine on **two** inputs, for
`a=268435456 & T[x]!=T[x+a]`. Now hide `a`. We have to show that
the large table accepts exactly the `x` for which such an `a` exists.

Read a suffix backwards. Mark every state from which the suffix can end
in acceptance. Do this in both machines, allowing either hidden bit at
each step in the small one. Prepending a bit updates all the marks.
The pair of sets can repeat. Once both possible updates of every pair
have been checked, induction handles suffixes of any length. A separate
check accounts for extra leading zeros of `x` when `a` needs more digits.

For this question there are only **33 distinct pairs**. Each includes
1,346,269 bits just for the answer. A small node count alone does
little good if the checker has to look up each transition individually.

The [column checker](../WalnutLean/Bulk.lean#L125) packs the bits in
natural numbers. Python proposes a sequence of shifts, masks and exchanges
for each digit, a way to gather all the destination marks in parallel.
How does Lean know that this program reads the right entries? Feed it
the low bit of every row number. Then the second bit, and so on. The
21 resulting bit vectors must exactly match the 21 bits of the stored
destinations. Lean also checks the range. The [lookup theorem](../WalnutLean/Bulk.lean#L139)
proves that these tests imply correct lookup for **every** set of marks.
The [projection theorem](../WalnutLean/BulkProjection.lean) uses that fact
for both inclusions.

The [lower bound](../Examples/BulkMinimum.lean) works for every exponent
$r$. Reading zero bits backwards leaves $r+1$ different possibilities
for the still-unseen power of two. Four more cases arise when its 1
is already in the suffix. The proof distinguishes the $r+5$ residual
conditions on the source. It gives no lower bound for other proof rules,
for a formula rewrite or for a human proof.

## Which other tables behave this way?

For the **same shift question** on four automatic words, here are the
answer rows and reverse nodes, separated by a slash. These are
[search counts](../benchmarks/bulk/counts.jsonl), without Lean timings.

| Word | 4095 | 4096 | 4097 |
| --- | ---: | ---: | ---: |
| Thue–Morse | 984 / 37 | 610 / 17 | 987 / 40 |
| Rudin–Shapiro | 16,380 / 51 | 16,384 / 20 | 16,388 / 54 |
| Period doubling | 25 / 37 | 27 / 17 | 27 / 40 |
| [H8](H8.md) | 27 / 30 | 64 / 23 | 27 / 34 |

There is little reason to use a large-table representation for the last
two rows here. Reversing a general automaton can itself be exponential,
and storing even one bit per answer row per node can become prohibitive.
The prototype stops at 1,024 reverse nodes by default. It handles one
projection from two binary tracks to one, with an ordinary proof for
the source. It does **not** solve the problem of checking a long chain
of million-state tables.

We checked two large exports, both with small reverse graphs. The
Thue–Morse run uses a shortcut for columns with a repeated block.
The Rudin–Shapiro run uses the general routing algorithm, which sorts
by destination, merges duplicates and scatters to the requested rows.
We have no minimality proof for the Rudin–Shapiro result.

| Word and offset | Small source | Answer | Reverse nodes | Generate Lean | Compile | Peak MiB | Kernel replay |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Thue–Morse $2^{28}$ | 32 | 1,346,269 | 33 | 8.0 s | 73 s | 3,140 | 9.5 s |
| Rudin–Shapiro $2^{18}$ | 25 | 1,048,576 | 26 | 19.5 s | 151 s | 7,122 | 13.6 s |

These are [importing files](../benchmarks/bulk/million.jsonl) with the
library prebuilt. Generation includes a small Walnut call, given the big
table on disk. Compile time and peak RSS are from one `lean -j1 -o` run.
Replay is the median of three `leanchecker` invocations on that module.
Neither includes generating the big table. The download above also
includes the library and is listed separately as `Complete`.

## Does the representation help?

Each row below holds the source, the answer and all earlier proof steps
fixed. The ordinary proof uses the two inclusion checks with
`--projection auto`. General uses packed columns. Short also uses the
repeated-block shortcut where applicable. Times are median Lean seconds
over three runs with imports built, in rotating order.

| Thue–Morse offset | Answer rows | Ordinary | General | Short |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 13 | 2.80 | 3.64 | 3.83 |
| 256 | 89 | 6.37 | 2.84 | 2.37 |
| 4096 | 610 | 53.07 | 5.07 | 4.44 |

The [full measurements](../benchmarks/bulk/pairs.jsonl) include source
sizes and peak memory. We also [checked the general method](../benchmarks/bulk/rudin.jsonl)
on the Rudin–Shapiro tables for 4096 and 4097. For a theorem that doesn't
need the actual table, [leave the distance free](Scale.md) or try
[induction](../Examples/Direct.lean) first.

## Reproduce

For the small example, only Lean is required.

```sh
lake build Examples.Bulk4
lake env lean Tests/BulkAudit.lean
```

With [stock Walnut](../README.md#regenerate-the-example-optional), Python
3.12 and NumPy (tested with 2.3.5), reproduce the same proof from a
locally generated big table. This avoids asking Walnut to export a
million states again. The proof includes the table, so the local table
builder needn't be trusted.

```sh
python3 scripts/bulk.py --walnut ../Walnut --shift 28 --local --standalone -o /tmp/Local.lean
gzip -dc standalone/Million.lean.gz | cmp - /tmp/Local.lean
WALNUT_HOME=../Walnut lake env python3 scripts/test_bulk.py
lake env python3 scripts/bulk_compare.py --walnut ../Walnut \
  --offset 16 --offset 256 --offset 4096 \
  --variant ordinary --variant general --variant short --runs 3
lake env python3 scripts/bulk_compare.py --walnut ../Walnut \
  --word RS --offset 4096 --offset 4097 --variant general
python3 scripts/bulk_compare.py --walnut ../Walnut --scan \
  --word T --word RS --word PD --word H8=build/H8.txt \
  --offset 4095 --offset 4096 --offset 4097
```

[Get H8.txt](https://cs.uwaterloo.ca/~shallit/Papers/H8.txt) before the
last command. The tests include every column on up to five states and
Lean rejection checks for a changed row, routing mask, output, graph edge
and missing padding.

### Original table provenance

The two large tables came from [this experimental Walnut checkout](https://github.com/corashallit/Walnut/commit/60a4770839de5291c669bf0d2dc9eaa86a3b4778)
(`walnut-index` in the [log](../benchmarks/bulk/walnut.jsonl)).
It changes how the subset map hashes numbered states and retains full
set equality. The corresponding [stock revision](https://github.com/Walnut-Theorem-Prover/Walnut/commit/9b553e6718ae5a2bb6d056c1ebc32858bce7b63b)
(`Walnut-latest`) produced a byte-identical Thue–Morse table at $2^{24}$.
We stopped the stock run at $2^{28}$ early. There is no stock comparison
at that size.

To generate both inputs with a built checkout at `../Walnut-index`,
use a fresh session per table. This can require several GiB of memory.

```sh
home="$(cd ../Walnut-index && pwd)"
for q in 'T[x]!=T[x+268435456]' 'RS[x]!=RS[x+262144]'; do
  d="$(mktemp -d)"
  printf '[strategy * Brz]def probe "%s"::\nexit;\n' "$q" |
    (cd "$d" && java -Xmx7g -jar "$home/target/Walnut-all.jar" \
       "--home-dir=$home" "--session-dir=$d" > output.log)
  sha256sum "$d/Result/probe.txt"
done
```

```text
587ce2fedaf4e998e92c0d1a4a1705b94f0e95e4935bfb1936d28b6b75ffe3b1  Thue–Morse
c438f2d363ec46a3bc0d3f57615bcc57d79d73da7a154e2f1ef4dc6857d578b9  Rudin–Shapiro
```

Set `TM` and `RS` below to the two paths printed by `sha256sum`. The
[exporter](../scripts/bulk.py) reads contiguous, complete `msd_2` rows
in the file's order. As with the ordinary generator, the external
parser and filenames are outside Lean. Inspect the Lean statement and
data when the identity of a particular file matters.

```sh
python3 scripts/bulk.py --walnut ../Walnut --shift 28 --table "$TM" -o /tmp/Million.lean
python3 scripts/bulk.py --walnut ../Walnut --source 'a=262144 & RS[x]!=RS[x+a]' \
  --word RS --hide a --general --namespace Examples.Rudin18 --table "$RS" -o /tmp/Rudin18.lean
lake env python3 scripts/recheck.py /tmp/Million.lean /tmp/Rudin18.lean
```

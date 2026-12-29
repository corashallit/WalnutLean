# Where the extremal repetitions of H8 begin

Cora Shallit and Jeffrey Shallit's [Proposition 6](https://arxiv.org/pdf/2612.10148v3#page=7)
shows that H8 is squarefree, rules out length $2p-3$ at period $p\ge6$,
and gives length $2p-4$ for infinitely many periods. Keeping the position
and period free in Walnut gives a more precise result.

## Theorem

Index H8 and the regular paperfolding signs $f$ from zero, with
$f(2k)=(-1)^k$ and $f(2k+1)=f(k)$. For $p\ge6$, a factor of length
$2p-4$ at position $i$ has period $p$ **if and only if**

$$
p=2^r,\qquad r\ge3,\qquad
i=kp+p/2-2,\qquad f(k)=f(k+1)
$$

for some nonnegative integers $k,r$. The period is its least period.
For each such power of two, **exactly one** start occurs in each aligned
interval $[2tp,(2t+2)p)$, for every $t\ge0$.

| Period | Length | First eight starts |
| ---: | ---: | :--- |
| 8 | 12 | 2, 26, 42, 58, 66, 82, 106, 122 |
| 16 | 28 | 6, 54, 86, 118, 134, 166, 214, 246 |
| 32 | 60 | 14, 110, 174, 238, 270, 334, 430, 494 |

[Lean statement using the paper's own definitions](../Integration/HankelEight.lean) ·
[Classification](../Examples/Hankel.lean) ·
[Counting and least period](../Examples/Distribution.lean)

If you use Walnut's paperfolding word for $f$, [check which P.txt you have](Indexing.md#why-one-letter-matters).
The two versions require different indices in the test for equal signs.

## How to see it

We ask for all pairs $(i,p)$ with no mismatch between the two copies,
using the square test for $1\le p<6$ and the length $2p-4$ test otherwise.

```text
(p>=1) & ~Ex ((i<=x & (x+4<i+p | (p<6 & x<i+p))) & H8[x]!=H8[x+p])
```

For example, when $p=8$, the two intervals compared have length four.
The [certificate](../Examples/HankelData.lean) proves the answer
automaton recognizes precisely this predicate for all padded inputs.
It has eight live states and one rejecting sink.

Read the binary digits of $i$ and $p$ together from the most significant
end. While $p$ has only leading zeros, four states track the parity and
paperfolding sign of the prefix of $i$ seen so far. At the first 1 of $p$,
write $k$ for the prefix of $i$ **including** the current digit. The machine
continues exactly when $f(k)=f(k+1)$.

The rest of the period must be all zeros. The remaining digits of the start
must be a zero, one or more ones, and a final zero. For a suffix of length
$r$ this spells $2^{r-1}-2$. This proves the formula in both directions.
[Locations.lean](../Examples/Locations.lean) gives the induction, and
[Hankel.lean](../Examples/Hankel.lean) checks the state labels against
Walnut's machine on every transition.

The signs $f(2t)$ and $f(2t+2)$ are opposite. The middle sign therefore
equals exactly one of them. Precisely one of $k=2t$ and $k=2t+1$ qualifies,
proving the count. All qualifying starts are even, so a run one letter
longer would force two consecutive qualifying starts. This proves the
upper bound. A smaller period would contradict that bound or squarefreeness.

## Replay from a checkout of WalnutLean

The main verification uses only the pinned Lean toolchain and the checked-in
certificates. Allow a few minutes and several GiB of memory for this example.

```sh
lake build Examples.Distribution
lake env lean Tests/HankelAudit.lean
```

To verify the link to [the authors' supplement](https://cs.uwaterloo.ca/~shallit/Papers/HankelEight.zip),
download the archive once and keep it outside the source tree.

```sh
mkdir -p build
curl -fL https://cs.uwaterloo.ca/~shallit/Papers/HankelEight.zip -o build/HankelEight.zip
python3 scripts/bridge.py build/HankelEight.zip
```

The script checks the hashes of `Construction.lean` and `Auto8.lean` and
works in a temporary directory. On Lean 4.33.1, it adapts two `simp` proofs
to the current simplifier. The definitions and theorem statements stay the
same. It imports no repetition theorem from the supplement. The bridge
checks all 44 digit transitions and 22 outputs, uses `Auto8.table_correct`
for all words and proves the paperfolding recurrences give the same signs.

For a completely unchanged supplement, run the same script with Lean
4.19.0, its original toolchain. This independently rebuilds the checker
and proofs in the temporary directory.

```sh
ELAN_TOOLCHAIN=leanprover/lean4:v4.19.0 python3 scripts/bridge.py build/HankelEight.zip
```

## Regenerate with stock Walnut

Use the [same build](../README.md#regenerate-the-example-optional) as
for Thue–Morse and the [published H8 automaton](https://cs.uwaterloo.ca/~shallit/Papers/H8.txt).

```sh
mkdir -p build
curl -fL https://cs.uwaterloo.ca/~shallit/Papers/H8.txt -o build/H8.txt
python3 scripts/generate.py --walnut ../Walnut --word H8=build/H8.txt \
  --namespace Examples.HankelData --keep build/trace-h8 \
  '(p>=1) & ~Ex ((i<=x & (x+4<i+p | (p<6 & x<i+p))) & H8[x]!=H8[x+p])' \
  -o build/HankelData.lean
diff -u Examples/HankelData.lean build/HankelData.lean
```

The SHA-256 of the H8 input used here is
`b07dda9af7c7168886a174b66af2825d10be9a718d2861b6c46cf96e2ed2d03a`.
The human-readable formulation and the certificates are part of an
independent experiment developed with OpenAI Codex, an AI agent. The
classification strengthens the statement of Proposition 6. Priority in
the wider literature has not been established.

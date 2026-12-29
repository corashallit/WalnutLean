# WalnutLean

WalnutLean turns a [Walnut](https://github.com/Walnut-Theorem-Prover/Walnut)
calculation into a **Lean 4 lemma** a referee can check and a coauthor
can use in a larger proof.

It handles questions about 2-automatic sequences. You can quantify over
positions and lengths, add and compare indices, and inspect letters.
For example, [Cora and Jeffrey Shallit](docs/H8.md) ask whether H8
contains two identical nonempty blocks back to back.

```text
def claim0 "Ei,n n>=1 & Au (u>=i & u<i+n) => H8[u]=H8[u+n]":
```

Walnut says `FALSE`. WalnutLean produces [Claim0.lean](https://raw.githubusercontent.com/corashallit/WalnutLean/main/standalone/Claim0.lean)
with the word table, statement and proof. Run `lean Claim0.lean` with
Lean 4.33.1 alone.

## What work can Lean skip?

Walnut finds pairs `(i,n)` where the blocks disagree somewhere.
After it discards the mismatch position `u` and minimizes the automaton,
how do we know every accepted pair really has a mismatch?

A finite graph supplies the proof. Lean checks the initial conditions
and each possible next digit. Induction covers all lengths without
replaying Walnut’s search.

For this step [our reference search](docs/Benchmarks.md#what-can-a-general-algorithm-improve)
visited 9,543 sets of states. The witness graph in the download has
787 nodes. Reading digits backwards gave a second proof with 18.
For [one family of Thue–Morse questions](docs/Separation.md), Lean
proves that this choice changes the minimum graph size from
exponential to linear.

Other uses include [classifying repetitions](docs/H8-locations.md)
and [proving bounds on sums](docs/Sums.md). A small answer can still
require huge intermediate tables. In [four comparisons](docs/Benchmarks.md#same-theorem-different-proof)
direct Lean proofs checked as fast or faster.

## Open questions

* Can we predict which reading direction gives a shorter proof?
* When does [sharing sets by union](docs/Intermediates.md) save work on large alphabets?
* Which [large tables](docs/Bulk.md) can a general lemma eliminate altogether?

[Guide and examples](docs/Guide.md) · [Supported syntax](docs/Guide.md#regenerate-the-example-optional) · [Benchmarks](benchmarks/README.md)

Independent research prototype developed with OpenAI Codex, an AI agent.

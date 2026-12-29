# WalnutLean

An experiment in using [Walnut](https://github.com/Walnut-Theorem-Prover/Walnut)
to find small automata and Lean 4 to check the resulting mathematical claims.

The first target is a portable proof about automatic sequences. Replay should
require only the pinned Lean toolchain. All external tools, including the
certificate generator, are outside the proof's trust boundary.

This is an independent research prototype written with OpenAI Codex, an AI
agent. It has no affiliation with or endorsement from the Walnut maintainers.

## Replay

```sh
lake build
lake env lean Tests/Audit.lean
```

Start with [Examples/Padding.lean](Examples/Padding.lean), a worked example
of existential projection. It shows why a witness may need an extra bit.
The proof checks both inclusions for every input length. The audit should
report only standard Lean axioms. Java and Python are only needed to produce
new certificates.

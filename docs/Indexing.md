# Which P.txt?

Try this line from the [paperfolding examples](https://cs.uwaterloo.ca/~shallit/Papers/paperf.txt).

```text
def factoreq "Ak (k<n) => P[i+k]=P[j+k]":
eval test "$factoreq(0,2,1)":
```

The first command asks when two length-`n` blocks agree. The second
compares just positions 0 and 2. What answer should you get?

| Source of `P.txt` | First eight letters | Answer |
| --- | --- | --- |
| [File linked with the examples](https://cs.uwaterloo.ca/~shallit/Papers/P.txt) | `00010011` | TRUE |
| [Walnut's word library at 88536d2](https://github.com/Walnut-Theorem-Prover/Walnut/blob/88536d23c71cda7062a3e9b3abf36e21d05d9313/Word%20Automata%20Library/P.txt) | `00100110` | FALSE |

[Walnut changed this table in 2023](https://github.com/Walnut-Theorem-Prover/Walnut/commit/3cb9cb2703462ececd8c338dcc4e826d4dcf5ed9).
The linked file has the earlier transitions. The name and the Walnut
command alone don't specify the indexing convention.

## What can we carry over?

Call the archived table `Old`. Ask Walnut if dropping its first letter
gives the word `P` in the newer library, everywhere.

```text
def align "An ((Old[n+1]=@0 & P[n]=@0) | (Old[n+1]=@1 & P[n]=@1))":
```

Walnut returns TRUE. WalnutLean gives us [the two tables](../Examples/PaperfoldData.lean#L12)
and a [proof of this query](../Examples/PaperfoldData.lean#L162) in the same file.
We can now prove a translation rule for **all** positions and lengths.

```lean
theorem transfer (i j n : Nat) :
    SameBlock wordOld (i+1) (j+1) n ↔ SameBlock wordP i j n
```

To read a block starting at 17 in today's word, start at 18 in the old
one. For a question specifically about the old position zero, you still
have to account for that first letter. A shift needn't preserve a
statement about a prefix.

If you define paperfolding by signs, take $u_{-1}=1$,
$u_{2t}=(-1)^t$ and $u_{2t+1}=u_t$ for $t\ge 0$. Read `0` as $+1$
and `1` as $-1$. The [last theorem](../Examples/Paperfold.lean#L63)
identifies `P[n]` with $u_n$ and `Old[n]` with $u_{n-1}$ for all
natural $n$. Here Lean uses both the Walnut result and a short
argument about what the four states remember. This is a way a reader
can check that a downloaded automaton implements the definition in
their own paper.

A related [three-letter example](MixedWords.md) asks what changes
when the last comparison in a command reads a different word.

## Why one letter matters

The [H8 location theorem](H8-locations.md) uses the condition
that two successive paperfolding signs agree. With the library table
this is `P[k]=P[k+1]`. With the archived one use
`Old[k+1]=Old[k+2]`. Lean checks [both versions](../Examples/H8Indexing.lean)
of the same theorem.

For example, at period 8 and `k=1` the proposed start is 10. Comparing
`Old[1]` with `Old[2]` gives a spurious match. The length-12 block
cannot have period 8 because H8 at position 10 is 434 and at 18 is 437.

```sh
lake build Examples.H8Indexing
lake env lean Tests/H8IndexingAudit.lean
```

## Check it

[Download Paperfold.lean](https://raw.githubusercontent.com/corashallit/WalnutLean/main/standalone/Paperfold.lean)
and run `lean Paperfold.lean` with Lean 4.33.1. The statements and
their axiom dependencies print at the end. The file imports only `Std`.

Or in this repository, inspect [the short proof](../Examples/Paperfold.lean)
and compare the transitions directly in [the audit](../Tests/PaperfoldAudit.lean).

```sh
lake build Examples.Paperfold
lake env lean Tests/PaperfoldAudit.lean
```

To regenerate, start with the [pinned Walnut checkout](../README.md#regenerate-the-example-optional).
Save the archived file under a different name. It is encoded in UTF-16.
Its SHA-256 before conversion is
`3cef7eb88092ef6d2afe48ec13fa466ffbda16479aec8014b0b318a5df3e03aa`.

```sh
mkdir -p build/fold
curl -fsSL 'https://cs.uwaterloo.ca/~shallit/Papers/P.txt' -o build/fold/archive.txt
sha256sum build/fold/archive.txt
iconv -f UTF-16 -t UTF-8 build/fold/archive.txt > build/fold/Old.txt
python3 scripts/generate.py --walnut ../Walnut --word Old=build/fold/Old.txt \
  --word P --namespace Examples.PaperfoldData --command Examples/paperfold.wal \
  --projection auto -o build/fold/PaperfoldData.lean
diff -u Examples/PaperfoldData.lean build/fold/PaperfoldData.lean
python3 scripts/bundle.py paperfold -o build/fold/Paperfold.lean
diff -u standalone/Paperfold.lean build/fold/Paperfold.lean
```

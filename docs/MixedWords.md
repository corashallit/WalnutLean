# Which word supplies the next letter?

Open the [period-doubling examples](https://cs.uwaterloo.ca/~shallit/Papers/periodd.txt)
linked from [Du, Mousavi, Rowland, Schaeffer and Shallit's paper](https://cs.uwaterloo.ca/~shallit/Papers/part2e.pdf).
Here are two definitions from the file.

```text
def factoreq "Ak (k<n) => PD[i+k]=PD[j+k]":
def rt2 "Er Es ($subs(r,j,p+1,n) & $subs(s,j,p+1,n) & $factoreq(r,s,p) & T[s+p] != T[r+p])":
```

`rt2` looks for two equal length-`p` blocks in the same window with
different letters immediately afterwards. `subs` keeps both occurrences
and the extra letters inside the window. **Which word supplies those
extra letters?** The blocks come from the period-doubling word `PD`.
The two extra letters come from the Thue–Morse word `T`.

This stood out when we expanded the calls for Lean. The generated
statement for `rt2` contains both `wordPD.get` and `wordT.get`.
It can be true and fully proved even when a reader expected `PD`
throughout.

## A difference you can see in three letters

At positions 2, 3, 4 the [archived PD](https://cs.uwaterloo.ca/~shallit/Papers/PD.txt)
reads `111` and `T` reads `101`. Take the equal one-letter blocks
starting at 2 and 3. The extra letters are `0` and `1` in `T`, or `1`
and `1` in `PD`.

| Query | As written | Use `PD` for both comparisons |
| --- | ---: | ---: |
| `$rt2(2,3,1)` | TRUE | FALSE |
| `$minrt2(2,3,0)` | FALSE | TRUE |
| `$minrt2(2,3,2)` | TRUE | FALSE |
| `$unbal2(2,3)` | TRUE | FALSE |

`minrt2` asks for the least length at which no such pair exists.
Length zero is allowed. In this window the answer changes from **2 to 0**.

The last row involves a separate definition. `unbal2` looks for two
palindromes with the same interior but different first letters. The file
compares their first letters in `T`. The very same comparison in the
[paperfolding examples](https://cs.uwaterloo.ca/~shallit/Papers/paperf.txt)
changes `$unbal2(0,3)` from TRUE to FALSE when we replace `T` with
the [archived P](Indexing.md). Its first three letters are `000`.

**Scope.** We looked at all seven command files linked with the paper.
These are the two with multiple word names in their predicates. The
only downstream call to `rt2` in the period-doubling file is in
`minrt2`. Neither file calls `unbal2`. In particular, `trapn` uses
the `minrt` branch and `baln` uses `unbal`. These examples tell us
neither which comparison the authors intended nor that any published
conclusion changes.

## When is a change harmless?

Fix the word used for the blocks. Consider replacing one binary word
by another for the final letter comparison. **Every `rt2` answer stays
the same exactly when the two words agree everywhere or one is the
bitwise complement of the other.** The same criterion holds if all
we see are the `minrt2` answers.

The two-letter windows already tell us everything. Set `p = 0`.
The two empty blocks agree, so `rt2` says exactly that adjacent letters
differ. Knowing the positions of all changes in a binary word leaves
just the choice of its first letter. Exchanging 0 and 1 everywhere
preserves every equality test.

[Read the short Lean argument](../Examples/MixedWords.lean) or
[download the self-contained file](https://raw.githubusercontent.com/corashallit/WalnutLean/main/standalone/MixedWords.lean)
and run `lean MixedWords.lean`. The proof gives both the general
criterion and the concrete answers. The definitions in this small file
are a mathematical transcription. We also ran the original definitions
and the stated substitutions in stock Walnut
([answers and dependencies](../benchmarks/mixed.jsonl)).

## Repeat the check

With the pinned [Walnut build](../README.md#regenerate-the-example-optional)
and Python 3, use the public files listed in [the manifest](../benchmarks/papers.sha256).

```sh
mkdir -p build
python3 scripts/papers.py build/catalogue --fetch > build/coverage.csv
python3 scripts/mixed.py build/catalogue --walnut ../Walnut
python3 scripts/bundle.py mixed -o build/MixedWords.lean
lean build/MixedWords.lean
```

The script checks file hashes, extracts only the definitions used by
the comparisons, and asks Walnut the questions above. To see why two
editions of `P.txt` also need care, see [Which P.txt?](Indexing.md).

# When would I use WalnutLean?

**If I already had a short induction, I'd keep it.** If a proof depends
on a Walnut calculation, I'd want a reader to have the precise statement,
the word tables and a proof they could check in Lean.

The useful unit is often **one lemma in the middle of a proof**.
A single calculation might settle all choices of a starting position,
length and period. A mathematician still chooses a good question,
identifies the word with the one in the paper and explains what the
answer implies. For instance, [two files called P.txt](Indexing.md)
use different indexing conventions. A Lean theorem translates block
comparisons between them.

## Who could use it?

| Who might use it? | What they need | What we could check |
| --- | --- | --- |
| An author or referee in combinatorics on words | A result that can travel with a preprint | The [H8 square test](H8.md) replays with only Lean. The optional [bridge](H8-replay.md) identifies the word with the paper's definition. |
| A researcher in additive number theory | A proof that a regular approximation covers all required sums | [Four calculations](Sums.md) give theorems about digit counts, including exact lists of exceptions. |
| Someone formalizing a larger theorem | A few lemmas about an automatic sequence, in the notation of the proof | Two Thue–Morse queries replace part of a [published Lean solution](#same-theorem-different-proof). The rest of that solution still checks. |
| A Walnut developer or an automata researcher | A way to test different search or minimization algorithms against a fixed specification | [Two proofs of the same projection](Separation.md) have provably different growth rates. A [second method](Bulk.md) checks even the rows of some very large answers. |

These are uses demonstrated on artifacts. We haven't measured how much
time a new user saves or whether they would adopt the tool.

## When does a calculation fit?

We used [worksheets linked from Jeffrey Shallit's bibliography](https://cs.uwaterloo.ca/~shallit/walnut-papers.html).
Of 887 occurrences of `def` or `eval`, including repeats in logs, only
40 could be parsed on their own. Resolving some earlier definitions
in the same file added 29. Removing 10 repeats from the first group
left **59 questions**. This is a narrow, related sample.

We gave each question three minutes for Walnut, certificate generation
and Lean together, using the same proof policy throughout. **29 of 59**
checked. Of those, 25 were definitions and four were `eval` commands.
All four successful `eval` commands came from the same sumset paper.
Even when the output is a table, a proof of exactly which tuples it
accepts can be useful in its own right.

| Commands that reached the trial | Checked |
| --- | ---: |
| Binary morphism helpers | 10 / 10 |
| Block and window definitions on automatic sequences | 11 / 16 |
| Regular approximations to sumsets | 4 / 6 |
| Three squares | 1 / 5 |
| Frobenius numbers | 0 / 18 |
| Circular exponents | 0 / 1 |
| Other parity helpers | 3 / 3 |

The counts refer to individual commands. For example, several morphism
definitions fit while the final questions used unsupported syntax.
None of the 16 sentences with all variables quantified finished in that
budget. In a [partial retry](../benchmarks/retries.jsonl) with 15 minutes,
two of those sentences did finish. We stopped the retries before covering
all timeouts, so we don't estimate a longer-budget success rate.

**A useful early warning is the number of edges in the proof.** Count
one edge for each graph node and possible column of input digits,
summed across the proof. In a binary calculation with five simultaneous
tracks, each node already has 32 edges. Fourteen questions timed out
before a proof file was ready. For the 45 files we could count, the
same three-minute budget gave these results.

| Edges | Checked |
| --- | ---: |
| Under 10,000 | 14 / 14 |
| 10,000 to 49,999 | 13 / 15 |
| 50,000 to 99,999 | 2 / 4 |
| 100,000 or more | 0 / 12 |

These are observations on one shared machine. A single edge can
involve many hidden states, and the [large-table checker](Bulk.md)
uses a different representation. On the 29 successes the median Walnut
time was 2.75 seconds and the median Lean time was 26.6 seconds.
Verification can easily cost more than discovery.

## Same theorem, different proof

Each row ends with the same Lean statement across the alternatives. The
times below are median seconds for three fresh Lean processes. The
WalnutLean column uses a prebuilt checker but **checks the generated
proofs in the timed file**. It excludes finding the automata and writing
the certificates. The last column adds the checker source to that file.

| Target | Direct Lean | WalnutLean | Including checker |
| --- | ---: | ---: | ---: |
| Two possible Thue–Morse shifts at $2^{26}$ | 1.57 | 3.12 | 9.81 |
| Characterize every distance with no monochromatic triple | 2.81 | 2.83 | 9.27 |
| Entire MathOverflow 452473 solution | 9.70 | 17.16 | 30.89 |
| H8, Proposition 6 | 20.51 | 104.29 or 207.94 | — |

The second row is effectively a tie. We saw no checking-time advantage
over the direct proofs here. The timings also say little about how hard
it was to *find* each proof.

For [MO 452473](https://github.com/lefttosolve2/open-math-agents/blob/f537c7366455f001640139997240a251744a4a48/proofs/mo-452473.lean),
credited there to @vadimloginov, we left the topology and final argument
alone. The replaced sections on overlaps and recurrence have **95
nonblank lines**. The replacement needs two Walnut queries, 23 lines
identifying the Thue–Morse machine with digit parity, and 16 lines using
the answers. The generator writes another **165 lines**. The complete
file grows from 16,371 to 46,108 bytes. This saves handwritten argument
if the same bridge can be reused. It costs file size and checking time.
Counting lines doesn't establish a saving in human or model effort.

For [Cora and Jeffrey Shallit's Proposition 6](https://arxiv.org/abs/2612.10148v3),
checking three translated commands took 208 seconds. Checking one
stronger classification and deriving the same proposition took 104.
The direct proof took about 21. The interesting payoff of the stronger
question is that we also learn [exactly where the repetitions start](H8-locations.md).

## What can a general algorithm improve?

A WalnutLean proof **is a Lean proof**. The distinctive choice is what
to expose to a search program. At a projection, for instance, a program
can keep the input and output tables fixed, vary the graph justifying
them, and have Lean check its choice. Ordinary Lean could implement
the same search. There is no inherent succinctness advantage over Lean.

We tried two such choices on stock Walnut's integration tests. Of 532
single-line `def` and `eval` literals, our parser accepted 69. Of those,
28 used a word. We tested all 28. These include closely related variants
of the same question.

* **Compare two letters at sums of indices.** The [carry rule](Carry.md)
  handles expressions like `T[i+k]=T[i+n+k]` directly. Both versions
  checked on all 28 inputs and agreed on the original formula and the
  final machine. Six exports were identical. Of the 22 that changed,
  all had fewer edges and fewer bytes. In 21 the median check was
  faster. The exception was `test218`, a question about later copies of
  a block.
* **Choose a direction for the proof.** With a single timing per file,
  14 exports changed and only eight got faster. By contrast, on the
  [controlled shift family](Separation.md) at exponent 26, changing
  direction took the last witness graph from 3,329 to 29 nodes, and
  median checking time from 209 to 6.2 seconds. Lean proves the node
  minima for those two rules. A [different family](Factoring.md) makes
  both rules expensive unless the formula changes too.

Here is the carry comparison by question. Times sum the individual
three-run medians in seconds. The six identical exports are omitted.

| Question | Cases | Edges before → after | Lean before → after |
| --- | ---: | ---: | ---: |
| Individual letters | 3 | 264 → 16 | 2.8 → 2.3 |
| Repeated or complementary blocks | 7 | 21,954 → 6,890 | 34.0 → 18.2 |
| Eventual periodicity | 2 | 4,835 → 2,735 | 10.0 → 6.5 |
| Return times | 7 | 38,828 → 31,884 | 45.6 → 39.9 |
| Block equality on three other words | 3 | 28,764 → 21,284 | 48.9 → 42.8 |

The clearest improvement here is for adjacent blocks. Direction also
helped on [H8's square test](H8.md). At one projection the source
has 441 states including the sink and the answer has two. Enumerating
reachable subsets in our reference construction gives 9,543. The
prefix witness used 787 nodes and the reverse witness 18. Median Lean
time for the whole query fell from 48 to 23 seconds, while peak memory
rose from about 1.2 to 1.5 GiB. The reference construction runs in
Python, independently of Walnut's internal search.

## What does a million states mean?

1. **Temporary subsets inside Walnut.** We never ask Lean to replay
   Walnut's whole search. In [one query](Scale.md#what-if-the-tables-are-already-small)
   stock subset construction reached 1,346,269 subsets. Stock Brzozowski
   reached only 29 in its largest determinization. Either way the final
   answer has one state. Beating the first solver would be a poor
   benchmark for verification.
2. **A table the proof actually needs.** We checked a Thue–Morse answer
   with [1,346,269 necessary states](Bulk.md) and a Rudin–Shapiro answer
   with 1,048,576. Both are shifted-letter comparisons with unusually
   small reverse graphs. The second check needed about 7 GiB. Those two
   examples say little about a long proof with many large intermediates.
3. **The certificate itself.** A small answer can require a large graph,
   many bits of state information per node, or both. A short list of
   states in the final answer is no guarantee that a calculation will fit.

## How much more work could we skip?

**For particular families, a lot.** The [proved separation](Separation.md)
and the [quantifier rewrite](Factoring.md) show that a change of proof
rule or a logically equivalent question can replace exponential growth
by linear growth. These are bounds on specific certificate formats.
They say nothing about the shortest possible Lean proof.

**For large computations in general, the evidence is mixed.**
On [Nicol and Frohme's intermediate automata](Intermediates.md),
exact predecessor sets fit a budget of 1,024 sets on 4 of 44
distinct inputs. Allowing unions reached 12 of 44. That
measures the search for a certificate. A small number of sets can hide
millions of references, and we have not verified all those exports in
Lean. We did check equivalence and minimality on all three binary
inputs using the separate exact method.

I would keep the interface between untrusted search and a small set
of proved rules. It leaves room to try different algorithms without
changing what a reader must trust. The most useful test for a new rule
is whether it lets someone check a whole class of previously inaccessible
lemmas, including the input tables and the cost of checking the rule.

[Reproduction instructions and raw observations](../benchmarks/README.md) ·
[What the H8 command gives a reader](H8.md) ·
[Try the indexing example](Indexing.md)

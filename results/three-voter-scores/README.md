# Three voters and tournament scores

**Partial result.** Conjecture 1 is verified through **30 alternatives**. The all-orders question remains open in this work. There are constructions for every two-level list, every three-level list containing the mean, and every list with either side of the sorted deviations bounded by four. A separate elementary theorem covers a growing interval around the mean. Two stronger proposed requirements fail in infinite families. The finite reductions below are computer-assisted. No proof assistant has verified the results.

## Question

Alexander Karpov and Daniel Karabekyan, [A Proof of the Kelly-Qi Conjecture on the Range of Borda's Rule](https://arxiv.org/abs/2612.15764v1), submitted 9 December 2026, [Section 10, Conjecture 1, p. 17](https://arxiv.org/pdf/2612.15764v1#page=17), give the following statement.

> Every tournament score sequence is the score sequence of the majority tournament of a unit profile.

There are three strict linear ballots. A unit profile splits every pair two votes to one. The list records outdegrees with multiplicities in nondecreasing order. Any orientation giving those scores is allowed. With one-based ranks and the highest rank best, the equivalent Borda totals are \(m+2+d_i\) by the paper's equation (3). The [screening note](SCREENING.md) gives source hashes, the exact TeX location including the equivalent formulation and a bounded prior-art check. I found no resolution of this conjecture in that search.

## Results

Use zero-based indices \(0\le i<m\), let \(d_i\) be the sorted scores and write \(e_i=d_i-i\). [PROOF.md](PROOF.md) and [QUARTETS.md](QUARTETS.md) give the arguments and [AUDIT.md](AUDIT.md) describes the checks.

| Result | Scope |
| --- | --- |
| Binary X-rays | The stronger condition from Proposition 2 holds for all orders through 25. One ballot ranks smaller scores first. Across the first 25 orders, 13,863,765,772 witnesses were checked directly. Duality, tight cuts and the bounded-slack theorem cover the remaining 193,924,536,581 lists. |
| Bounded Landau slack | The stronger X-ray condition holds for every length if every prefix slack is at most 36. The [finite-state calculation](SLACK.md) checks closure under every permitted next score. |
| Two staircases | The stronger X-ray condition holds for \(e=(a,a-1,\ldots,1,0,\ldots,0,-1,\ldots,-a)\) with an arbitrary nonempty run of zeros, by an [explicit rank pairing](STAIRCASE.md). |
| Finite extension | A minimum-slack split proves that the binary result through any \(N\ge2\) implies Conjecture 1 through \(N+2\). Further finite reductions use designated candidates, small groups at the ends of the list and direct residual checks. The resulting unrestricted conclusion reaches 30. |
| Two score levels | [Every two-level score sequence](TWO-LEVELS.md) works by an elementary recursion for two rank permutations followed by separation into parity classes. The multiplicities may be unequal. One voter ranks higher scores first. |
| Common multiplicity | If every noncentral score occurs a multiple of \(c\) times, \(c\ge 2(\max d_i-\min d_i)-\gcd_i \lvert 2d_i-(n-1)\rvert\) suffices. The [walk proof](TWO-LEVELS.md) permits arbitrarily many levels. |
| Three levels including the mean | All such lists work. Remove surplus central margins, split at a tight cut in the auxiliary rank problem, then restore the central margins. See [the three-level construction](TWO-LEVELS.md). |
| One-sided bound | At any order, \(\max e_i\le4\) **or** \(\min e_i\ge-4\) suffices, with no restriction on the number of sign changes. The construction uses a finite list of verified interval diagrams. The other extreme may be arbitrarily large. Voter 1 ranks larger scores first. When all positive deviations precede all negative ones, the construction also attains the minimum possible number of upsets. Four is sharp for this combined conclusion. |
| Scores near the mean | For every integer \(B\ge1\), if all scores differ from \((n-1)/2\) by at most \(B\) and \(n\ge700B^4\), the [block-exchange construction](NEAR-MEAN.md) proves the conjecture without a finite search. The [weighted version](PACKETS.md) improves the sufficient size to \(CB^{7/2}\) for an unspecified absolute \(C\). With \(K\) distinct scores, \(n\ge3000K^2B^2\) also suffices. |
| Elementary cases | Separate constructions handle a one-sided bound of two, the equal-multiplicity case independently, prefix balance at every deviation magnitude, and several families near the mean score. |
| Minimum upsets | With voter 1 ranking larger scores first, a specific 16-term sequence needs 26 upsets. Its ordinary minimum is 25. Every smaller sequence attains the ordinary lower bound with this ballot. The additive excess is unbounded even among lists with strict proper prefix inequalities. |
| Transitive classes | Every list through 14 admits two transitive classes whose cross edges follow a common order. Two classes fail at 15. For every \(u\ge3\), the list with three copies of \(u+1\) and \(6u\) copies of \(3u+2\) has a unit profile but defeats this construction with any number of classes. |

The ordering condition for the X-ray assertion is stronger than the question being studied. The lifting argument leaves the first ballot free. The two obstructions impose extra conditions and give no counterexample to Conjecture 1.

## Finite coverage

The [first X-ray receipts](verification/reduced.txt) cover orders through 24. [Further receipts](verification/crest.txt) separate the strict lists with maximum prefix slack above 36 for exact search, since the finite-state theorem discharges the others. Both files include counts and stream fingerprints by order. The initial check with no reductions also constructed a witness for each of the 363,422,116 lists of sizes 1 through 20. Prior finite evidence through 20 is discussed in the screening note. I make no priority claim.

For the remaining sizes the [extension receipts](verification/extension.txt) use the following induction. A proper tight cut only requires Conjecture 1 at smaller orders. The two extra sizes after the X-ray range follow from the general lifting theorem. Larger sizes use the two ends of the list as prescribed in the proof. A mixed split, a designated candidate or a small verified profile can handle a whole class of lists. Each remaining record gets an explicit checked witness. A repeated minimum may cause the same list to occur more than once in the residual stream.

| Size | X-ray premise through | Positions used in extension | Residual records |
| ---: | ---: | ---: | ---: |
| 25 | 22 | 3 | 0 |
| 26 | 23 | 3 | 0 |
| 27 | 23 | 4 | 0 |
| 28 | 23 | 5 | 2,383,696 |
| 29 | 24 | 5 | 10,808,582 |
| 30 | 25 | 5 | 47,650,221 |

Orders 25 through 27 are also covered by the X-ray range and the two-step theorem. A reported zero means the inequalities and smaller profiles suffice. For the remaining rows the compiled checker tested every pair of every remaining profile.

## Reproduce the checks

Run from the `verification/` directory. Python scripts use only the standard library, tested with CPython 3.13.5. The local project and lock record that version for `uv`. The C++20 program is single-threaded. Place binaries and output outside the checkout.

```sh
export DATA=/root/data/math-research/three-voter-scores
mkdir -p "$DATA"
export TMPDIR="$DATA" PYTHONDONTWRITEBYTECODE=1
python3 verify.py
python3 search.py --through 13 --sample-through 20 --write "$DATA/checked.jsonl"
python3 verify.py "$DATA/checked.jsonl"
python3 lift.py --through 14 --largest-half 60
python3 paths.py --through 14
python3 triples.py
python3 phases.py --through 14
python3 export.py > "$DATA/templates.jsonl"
python3 -I -B audit.py < "$DATA/templates.jsonl"
g++ -std=c++20 -O3 -march=native -Wall -Wextra -pedantic -shared -fPIC quartets.cpp -o "$DATA/quartets.so"
python3 quartets.py --domain | diff -u quartet-inputs.txt -
python3 -I -B quartet_audit.py | diff -u quartet-inputs.txt -
python3 quartets.py --decode-every 1 | diff -u quartet-results.txt -
python3 four.py --through 14 --stress 3000
python3 rotations.py --through 14
python3 two_levels.py --through 151
python3 repetitions.py
python3 staircase.py --through 101
python3 middle.py --through 55
g++ -std=c++20 -O3 -march=native -Wall -Wextra -pedantic margins.cpp -o "$DATA/margins"
{ "$DATA/margins" 1 13 1 && "$DATA/margins" 1 17 2; } | diff -u margins.txt -
python3 walks.py
python3 packets.py
python3 few_levels.py
python3 obstruction.py
python3 robust.py
python3 minimum.py --through 16
python3 chains.py --through 14
python3 probes.py
python3 doors.py
g++ -std=c++20 -O3 -march=native -Wall -Wextra -pedantic doors.cpp -o "$DATA/doors"
{ "$DATA/doors" 1 15 && "$DATA/doors" 1 18 --strict; } | diff -u doors.txt -
python3 marked.py --through 12 --marked-through 11
python3 extension.py --through 13 --sample-through 21
python3 receipts.py
```

The Python search checks every Landau list through the chosen order. Its larger test set includes **all** lists with at most three distinct scores, transitive, regular, nearly regular, skewed and boundary examples, and fixed-seed tournaments. The checker reads JSON lines with the keys `scores` and `ballots`, using candidate names 1 through \(m\) from best to worst.

```sh
python3 verify.py --landau 1 1 2 2
printf '%s\n' '[[1,2,3],[2,3,1],[3,1,2]]' | python3 verify.py --compute
python3 two_levels.py 3 3 3 3 3 9 9 9 9 9 9 9 9 9 9 | python3 verify.py -
python3 lift.py 1 1 2 2 | python3 verify.py -
python3 phases.py 1 1 2 2 | python3 verify.py -
python3 four.py 4 4 4 4 4 4 4 4 4 | python3 verify.py -
```

The four-step proof checks 4,997,882 full-group requests and 56 further tail cases. A request can cover multiple ways of using the smaller rows. The complete run returned 16,056,872 positive answers, all checked by the native program and decoded independently by Python. The solver uses bounded search for a witness. Every unresolved request has to pass the separate fallback in Section 5 of [QUARTETS.md](QUARTETS.md).

The bounded-slack check uses a window of ten positions on each side. The larger run took about seven minutes on one CPU and under 900 MiB here. The smaller Python implementation uses separate storage and counts every comparison on sample reconstructed profiles.

```sh
g++ -std=c++20 -O3 -march=native -Wall -Wextra -pedantic slack.cpp -o "$DATA/slack"
"$DATA/slack" 12 10
python3 slack_audit.py 12 10
"$DATA/slack" 36 10 | diff -u slack.txt -
```

Rebuild the longer X-ray computation with

```sh
g++ -std=c++20 -O3 -march=native -Wall -Wextra -pedantic exhaust.cpp -o "$DATA/exhaust"
"$DATA/exhaust" 1 23 --reduce > "$DATA/replay.txt"
g++ -std=c++20 -O3 -march=native -Wall -Wextra -pedantic part.cpp -o "$DATA/verify-part"
python3 parts.py 24 "$DATA/verify-part" "$DATA/replay-parts24.txt" >> "$DATA/replay.txt"
python3 receipts.py "$DATA/replay.txt"
sed -E 's/ seconds=.*$//' "$DATA/replay.txt" | diff -u reduced.txt -
g++ -std=c++20 -O3 -march=native -Wall -Wextra -pedantic crest.cpp -o "$DATA/crest"
python3 crest.py 25 "$DATA/crest" "$DATA/replay-crest25.txt" > "$DATA/replay-crest.txt"
python3 crest.py --audit "$DATA/replay-crest.txt"
diff -u crest.txt "$DATA/replay-crest.txt"
```

The checkpointed run uses a faster search order. Supply a new checkpoint path to replay from scratch. Reusing the same path resumes after its last completed range. Omit `--reduce` in the monolithic build to construct a witness separately for every list. The reduced check tests one representative of each dual pair of lists with no proper tight cut, including all self-dual lists, then counts tight-cut decompositions by their unique first block. Replaying only the receipts checks the counts. Replaying the compiled program also checks the witnesses.

Reproduce the finite extension with

```sh
g++ -std=c++20 -O3 -march=native -Wall -Wextra -pedantic -DFAST_SEARCH -DBATCH_CHECK exhaust.cpp -o "$DATA/fastbatch"
python3 finite.py 25 3
python3 finite.py 26 3
python3 finite.py 27 4
python3 finite.py 28 5 --write "$DATA/extended-28.bin"
"$DATA/fastbatch" 28 2383696 < "$DATA/extended-28.bin"
python3 finite.py 29 5 --write "$DATA/extended-29.bin"
"$DATA/fastbatch" 29 10808582 < "$DATA/extended-29.bin"
python3 finite.py 30 5 --write "$DATA/extended-30.bin"
"$DATA/fastbatch" 30 47650221 < "$DATA/extended-30.bin"
```

The export step alone does not check the residuals. The batch build reads one byte per score and verifies the expected number of complete records. Compare the output, including the SHA-256 printed by Python, with the extension receipts.

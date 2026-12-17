# The cutting distance to shuffle squares is unbounded

Lean 4 proofs, a paper draft and supporting code for a result in combinatorics on words.

A **shuffle square** is a word that splits into two interleaved copies of the same word: `010111` splits into `011` and `011`. Every letter of a shuffle square occurs an even number of times. A word with that property is called a **tangram**.

Not every tangram is a shuffle square, so one can ask how many cuts are needed to turn it into one by cutting it into pieces and reordering them. Grytczuk, Pawlik and Pleszczyński conjectured in [More Variations on Shuffle Squares](https://doi.org/10.3390/sym15111982) (*Symmetry*, 2023) that a constant number of cuts is enough for each alphabet size k, and that k cuts are enough for k ≥ 3.

**Both statements are false for every k ≥ 3.** No constant number of cuts is enough.

```lean
theorem no_constant_three {k : Nat} (hk : 3 ≤ k) :
    ¬ ∃ c, ∀ w : List (Fin k), IsTangram w → CutsTo ShuffleSquare c w
```

> **Status (December 2026): draft, not peer reviewed.** The Lean proofs have been checked by machine. No mathematician has reviewed the written proofs yet. We found no earlier proof of these results, but if you know of one, please open an issue.

## Results

In the table, s(k) is the largest number of cuts ever needed to turn a tangram over k letters into a shuffle square. r(k) is the same for *reverse* shuffle squares, where one copy is read backwards.

| Result | Conjectured | Proof |
|---|---|---|
| s(k) is infinite for every k ≥ 3 | s(k) = k | Lean |
| r(k) is infinite for every k ≥ 5 | r(k) = k | Lean |
| `00211120111111022222221000001210` needs at least 4 cuts, so s(3) ≥ 4 | s(3) = 3 | Lean |
| r(k) is infinite for k = 3 and 4 | r(k) = k | Written proof only |
| For k ≥ 3, words of length n need up to order n / log n cuts | – | Written proof only |

**Still open:** the case of two letters. The conjecture there is that two cuts are always enough. A heuristic search over lengths 24 to 44 found no counterexample.

## Check the proofs

You need Lean 4 and nothing else; the proofs do not use Mathlib. With [elan](https://github.com/leanprover/elan) installed, the version in `lean-toolchain` (4.37.1) is selected automatically.

```bash
lean/build_unbounded.sh   # the main theorems, under a minute
lean/build_word32.sh      # the 32-letter word, about 7 minutes on 2 cores
```

The second script runs two jobs at a time. Set `JOBS` to change that, and allow about 4 GB of memory per job.

Each script prints the axioms used by the final theorems. Expect only Lean's three standard ones:

```
'Cutting.no_constant_three' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no `sorry` and no `native_decide`. The theorem `no_constant_three` was also replayed with `leanchecker` and accepted by [nanoda](https://github.com/ammkrn/nanoda_lib), an independent checker written in Rust.

### What to review by hand

Lean guarantees that the theorems follow from the definitions. It cannot tell whether the definitions say what they should. There are five of them, at the top of [`lean/unbounded/Unbounded.lean`](lean/unbounded/Unbounded.lean):

| Definition | Meaning |
|---|---|
| `Interleave s t w` | `w` splits into disjoint subsequences `s` and `t` |
| `ShuffleSquare w` | `w` splits into two copies of some word |
| `ReverseShuffleSquare w` | `w` splits into some word and its reversal |
| `IsTangram w` | every letter occurs an even number of times |
| `CutsTo P m w` | `w` can be cut into at most `m` pieces that can be reordered into a word with property `P` |

`CutsTo` counts pieces, not cuts: `m` pieces means `m - 1` cuts. Pieces can be reordered but not reversed, as in the original paper. [`Sanity.lean`](lean/unbounded/Sanity.lean) tests the definitions on small words.

## Why it is true

Cutting a word of length n in q places and reordering the pieces gives at most (q + 1)·n^q words. If shuffle squares are exponentially rare among tangrams, a fixed q cannot reach all tangrams.

- **Five letters or more.** There are at most (4k)^(n/2) shuffle squares of length n and at least k^n / 2^k tangrams. For k > 4 the tangrams win.
- **Three letters or more.** That count is too weak for k = 3 and 4, so we count only words made of long runs, `0…01…12…20…0`. The Lean proof reads such a word run by run and tracks how far one copy is ahead of the other. It gives each state a weight, chosen so that the total weight shrinks by at least 20% per run compared with the number of words.

The paper proves the three-letter case in a different way, by counting the possible matchings between runs. That argument also gives the n / log n rate.

## Repository layout

```
paper/            the draft article (LaTeX and PDF)
lean/unbounded/   no constant number of cuts suffices
lean/word32/      the 32-letter word
checks/           Python scripts, no dependencies
search/           C programs used to find and tabulate words
```

Where to find things in `lean/unbounded/`:

| File | Content |
|---|---|
| `Unbounded.lean` | Definitions, and the theorem for k ≥ 5 (both kinds of shuffle square) |
| `Queue.lean` | Reading a word run by run |
| `Potential.lean`, `Ineq.lean`, `Shrink.lean` | The weights, and the proof that they shrink |
| `Count3.lean` | Counting words with the weights |
| `Three.lean` | The theorem for k ≥ 3 |

## Other checks

These scripts test the results numerically. They are not part of any proof.

```bash
# Check the 32-letter word without Lean (about 2 seconds)
python3 checks/verify.py 00211120111111022222221000001210

python3 checks/lemma.py   # key inequality of the written proof, on random examples
python3 checks/rev.py     # the same for reverse shuffle squares
python3 checks/count.py   # lengths at which counting alone forces more than k cuts
python3 checks/const.py   # constants used in the written proof
```

To recompute the table of cutting distances for three letters:

```bash
mkdir -p search/bin
gcc -O3 search/exhaustive.c -o search/bin/exhaustive -lm
search/bin/exhaustive ex 3 14
```

Each output line lists how many words need 0, 1, 2, … cuts, up to renaming the letters. For lengths 6 to 14 the counts match Table 1 of the 2023 paper. Use `18` instead of `14` for the full table in our paper, which takes about 4 minutes.

## Use of AI

The proofs, the Lean code, the computations and the first draft of the paper were produced by Claude Opus 5.5 (Anthropic), working at the request of the repository owner.

## References

- J. Grytczuk, B. Pawlik, M. Pleszczyński, [More Variations on Shuffle Squares](https://doi.org/10.3390/sym15111982), *Symmetry* 15 (2023), 1982. Source of the conjectures (numbers 3 to 6).
- J. Grytczuk, B. Pawlik, A. Ruciński, [Shuffle squares and ordered nest-free graphs](https://arxiv.org/abs/2503.22043), 2025. Restates the conjecture that k cuts are enough for every k ≥ 2.
- X. He, L. Post, [Asymptotically half of binary words are shuffle squares](https://arxiv.org/abs/2512.12077), 2025. Shows why this counting method cannot work for two letters.

The paper has the full list.

## License

- The code and Lean proofs (everything outside `paper/`) are under the [MIT License](LICENSE).
- The paper (`paper/`) is under [Creative Commons Attribution 4.0 International](paper/LICENSE) (CC BY 4.0).

© 2026 Clément Camin

# How much memory does a one-dependent sequence need?

**Sinity · 28 December 2026 · Research preprint**

[Paper (PDF)](one-dependent.pdf) · [LaTeX](one-dependent.tex) · [Lean](lean/) · [Programs](programs/)

In a one-dependent sequence the letters before and after any single place are independent. A predictor who reads all earlier letters can still gain from the distant past. How much is lost with only *w* letters?

- **Without stationarity** (Theorems 1 and 2). The exact answer for any numbers of reads and any weights. With *w* reads before each guess, *n* places and *q* letters the largest total loss is ⌊*n*/(*w* + 2)⌋ log₂ *q* bits.
- **Bounded information** (Theorem 3). The same question if a bounded amount of information may cross each point between two places.
- **Stationary bits** (Theorems 4 and 5). If each bit is a function of two neighbours in an independent sequence, the largest loss is (0.345897… + o(1))/*w* bits, and the paper describes all extremal sequences. For all stationary one-dependent bits it is at most 0.7923/(2⌊(*w* + 2)/2⌋).
- **No loss** (Theorems 6 and 7). With three letters the loss can vanish from any prescribed *w* on and not earlier. There are sequences that need only finitely many letters and lose this property if any letters are merged.
- **Random memory** (Theorems 8 and 9). A finite criterion says when almost every past ends with a word that erases what came before. For block factors of independent sequences [Valdemar1703](https://github.com/lefttosolve2/open-math-agents/pull/276988) and [sturdy4days](https://lefttosolve.com/p/mo-16417) had such criteria before, in Lean. The first such word can be arbitrarily long.

The best constant for all stationary one-dependent bits is open.

This paper replaces four earlier ones: [*Predicting one-dependent bits with a short memory*](../short-memory.pdf), [*The exact price of predicting from a few fresh reads*](../fresh-reads.pdf), and in another repository [*Finite memory under one-dependence and its loss under every merger*](https://github.com/Sinity/words-from-lists/tree/main/papers/one-dependent) and a [paper on memory words](https://github.com/Sinity/words-from-lists/blob/main/papers/memory/memory.pdf). Their files stay in place.

## What Lean proves

| Paper | Declaration | Scope |
| --- | --- | --- |
| Theorem 1, for every finite alphabet, all numbers of reads and all real weights | `weighted` in [`lean/fresh-reads`](lean/fresh-reads/) | complete |
| The case of bits with equal numbers of reads, for more general losses in the lower bound | [`FreshReads.lean`](lean/FreshReads.lean) | complete |

**Written proofs, not in Lean:** all other results. The digits of the constants in Theorem 4 are enclosed in exact arithmetic. The other programs check finite examples.

A separate AI session of the same model family read the whole paper, tested its steps with programs of its own and rebuilt the Lean files. There was no human review, and we make no claim of priority.

## Reproduce

```sh
bash one-dependent/programs/check.sh    # about 15 seconds, Python 3.9 or later, no packages
bash one-dependent/lean/check.sh        # Lean 4.37.1, downloads a built Mathlib, then about two minutes
```

To typeset the paper, run `pdflatex one-dependent.tex` three times in this folder.

AI systems developed the arguments, programs, formal proofs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.

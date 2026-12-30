# Merged Markov chains, a Markov-like system, moving averages and ruin

**Sinity · 29 December 2026 · Research preprint**

[Paper (PDF)](markov-and-ruin.pdf) · [LaTeX](markov-and-ruin.tex) · [Lean proofs](lean/) · [Programs](programs/)

The paper treats four questions from MathOverflow on Markov chains and random sequences. The four parts can be read independently.

- **Merging states** (Section 2, [question 191960](https://mathoverflow.net/questions/191960)). Merge a set of states of a finite Markov chain into one of its members. The long-run average cost of the original chain lies between the least and the largest cost of the merged chains, for every initial state and every cost. For two states the lower bound is the claim of the question, which [was proved earlier in Lean](https://lefttosolve.com/p/mo-191960).
- **A Markov-like system** (Section 3, [question 161089](https://mathoverflow.net/questions/161089)). The equations π*ᵢ* Σ*ⱼ*≠*ᵢ* π*ⱼ* = Σ*ⱼ*≠*ᵢ* π*ⱼ* a*ⱼᵢ*, *i* = 1, 2, 3, with positive a*ᵢⱼ* off the diagonal have exactly one nonzero nonnegative solution. It is positive, and the iteration of the question converges to it from nearby starting points. With four variables there can be three positive solutions. [Left to Solve](https://lefttosolve.com/p/mo-161089) has a Lean proof for a formal version in which every nonnegative solution has zero coordinates. [Cameron-Lyons](https://github.com/lefttosolve2/open-math-agents/issues/235670#issuecomment-8157073876) proved existence and uniqueness for positive entries there before us, on 28 December 2026, and global convergence if the two entries in each column differ by a factor of less than 9.
- **Moving averages** (Section 4, [question 428247](https://mathoverflow.net/questions/428247)). A moving average *X*(*t*) = Σ *aⱼ* ε(*t* − *j*) with square summable coefficients, not all zero, and uncorrelated innovations is strictly stationary if and only if the innovations are. No invertibility is needed. A version on [Left to Solve](https://lefttosolve.com/p/mo-428247) that allows all coefficients to vanish is false, and Left to Solve marks it as mis-stated.
- **Ruin** (Section 5, [question 401749](https://mathoverflow.net/questions/401749)). A reserve gains a premium *c* per step and pays claims that equal *d* with probability 1 − *q* and are Pareto with tail √(*b*/*y*) otherwise. Ruin is certain, which is [known](https://lefttosolve.com/p/mo-401749), and its time has an exponential tail. Given survival for a long time, the average claim stays just below *c*, so the conjecture of the question holds for every candidate mean μ ≥ min(*d*, *b*) and determines none. For *c* > *d* and *q* → 0 the ruin time τ satisfies *q*²τ ⇒ (2(*c* − *d*)/(π*b*)) *U N*², with *U* uniform and *N* standard normal.

Open: whether the iteration of Section 3 converges from every positive starting point. It did in all numerical tests.

## Proof status

All theorems have written proofs. The [Lean directory](lean/) formalizes the core result in each of the four sections: the merged-chain bounds, the three-variable positive fixed point and its local convergence, the stationarity and recovery theorem for moving averages, and the survival bound, certain ruin and exponential moment. Its README states the exact scope; the sharp ruin asymptotics, conditional selection result and four-variable example are not formalized. The paper predates this formalization.

The example with four variables in Section 3 rests on an exact Gröbner basis computation. No other written proof depends on a program. A separate AI session of the same model family derived all written proofs again and tested the results with programs of its own. Its corrections are included. There was no human review, and we make no claim of priority.

## Reproduce

With Python 3.10 or later. `three-states.py` needs SymPy, NumPy and SciPy, `innovations.py` needs NumPy, the other two only the standard library.

```sh
for p in merged-states three-states innovations ruin-selection; do python3 -B programs/$p.py; done    # about 10 seconds
```

To typeset the paper, run `pdflatex markov-and-ruin.tex` three times in its folder.

AI systems developed the arguments, programs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.

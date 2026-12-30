# Entropy of determinantal processes

Papers about determinantal processes, mostly stationary ones on the integer lattice
with two states, and about dependent sequences.

| Paper | Result | Proof |
| --- | --- | --- |
| [Word probabilities of determinantal processes](word-probabilities/) ([PDF](word-probabilities/word-probabilities.pdf)) | The Rényi entropy rates exist for every measurable symbol and every positive order. They count the likely words and give the length of the longest common word of several sampled positions. | [Lean](word-probabilities/lean/) for the rates (Theorem 1) and a counterexample on two sites (Theorem 6); the rest written |
| [How pairs control the entropy of a determinantal process](pairs-entropy/) ([PDF](pairs-entropy/pairs-entropy.pdf)) | The total dependence is at least the sum over pairs, and at most a constant times that sum and a logarithm. The largest entropy for a given distribution of values, and the entropy bound attained by the sine process. | Written, with [numerical checks](pairs-entropy/programs/) |
| [Cut ranks and determinantal prediction](cut-ranks/) ([PDF](cut-ranks/cut-ranks.pdf)) | The exact largest influence of the exterior of a window on predictions inside, when the ranks of the kernel across all cuts are given | Written, with [exact finite checks](cut-ranks/programs/) |
| [When is determinantal prediction continuous?](continuity/) ([PDF](continuity/continuity.pdf)) | Exact conditions for almost sure continuity, given all other bits in every dimension or the past on the line. Two tests for continuity at every observation. Rates for finite range, and a counterexample in the plane. | [Lean](continuity/lean/) for the past on the line (Theorem 2); the rest written, with [exact finite checks](continuity/programs/) |
| [How far back must one look? Determinantal processes of finite range](bandwidth/) ([PDF](bandwidth/bandwidth.pdf)) | If the kernel has range *b*, the loss from seeing only the last *w* bits is at worst exp(−Θ(*w*/*b*²)), and much smaller on average. Exact orders for range one. | Written, with [two inequalities in Lean](bandwidth/Proof.md) |
| [How dense can a finitely dependent hard-core process be?](hard-core/) ([PDF](hard-core/hard-core.pdf)) | The maximal density lies between 0.36127578 and 0.3615 at range two, and between 0.3817 and 0.4 at range three. The exact maximum in three classes at range two. | [Lean](hard-core/lean/) for the [two bounds at range two](hard-core/lean/bounds/) (Theorem 1) and renewal processes (Theorem 2). Other bounds use [exact computation](hard-core/programs/) |
| [How much memory does a one-dependent sequence need?](one-dependent/) ([PDF](one-dependent/one-dependent.pdf)) | The exact largest loss of a predictor that rereads only a few letters, for all numbers of reads and weights. Bounds of order 1/*w* for stationary bits, and when nothing is lost. | [Lean](one-dependent/lean/) for the first result (Theorem 1); the rest written, with [checks](one-dependent/programs/) |

There are also papers on
[one discrete draw for a continuous determinantal process](pool/) and
[order statistics that preserve a determinantal law](extraction/). The [Lean proof](extraction/lean/) classifies every selection of ranks. A paper on
[merged Markov chains, a Markov-like system, moving averages and ruin](markov-and-ruin/)
treats four questions that are not about determinantal processes. Its proofs are written.
A paper on [two independent copies of a Markov chain](two-copies/) finds the spectral gap of the pair
and asks when the variance of an eigenfunction grows from a fixed start. Its proofs are written, and
[Lean](two-copies/lean/) proves one example.
[Skorokhod representations for exchangeable arrays](exchangeable-arrays/)
([PDF](exchangeable-arrays/exchangeable-arrays.pdf)) gives two transport
tests for almost sure convergence. In one example all edges can
converge almost surely when each graph paired with the limit is
exchangeable. Requiring the whole sequence to be jointly exchangeable
forces every edge to oscillate almost surely.
The array proofs are written. Lean checks finite rational estimates
in Lemma 10.
[Convex hulls of random walk endpoints](walk-hulls/) ([PDF](walk-hulls/paper.pdf)) takes several independent
walks with a common centred step at the same time. It finds how heavy the tails of the step must be for the
convex hull of their positions to escape from zero, up to a constant in the exponent.
A companion on [deterministic coordinate erasures](coordinate-erasures/) ([PDF](coordinate-erasures/paper.pdf))
finds the exact constant for one method of constructing such walks. Both have written proofs only.
[The cost of deleting bonds in planar percolation](bond-deletion/) ([PDF](bond-deletion/deletion.pdf)) asks how much
the threshold of the square grid rises when an independent random process deletes edges, no two of which share a vertex.
Its theorems have written proofs. Lean checks only [finite steps](bond-deletion/lean/) and the
[domination lemma for finite inputs](bond-deletion/read-product/).
[The sharp power for long-run variance on the half-integer lattice](long-run-variance/) ([PDF](long-run-variance/variance.pdf))
asks how slowly the variance of a sum can grow for a stationary one-dependent sequence of half-integers, and finds the
order up to logarithms. [Lean](long-run-variance/lean/) proves Theorem 1 and Proposition 2, including attainment for large bounds and the sharp exponent.
Eighteen earlier papers in this repository are now part of these seven. They are listed [below](#earlier-papers), and their files stay in place.

## Proof status

Sinity directed the research. AI systems developed and reviewed the
arguments and wrote the papers and the Lean proof. No human mathematical
review is claimed.

In `word-probabilities.pdf`, Lean proves **Theorem 1**, the existence of the entropy rates
with all its parts, and **Theorem 6**, the counterexample on two sites. The other theorems
there, and all theorems in `cut-ranks.pdf`, `pairs-entropy.pdf` and `bandwidth.pdf`, have written proofs only.

Lean also proves one main theorem in each of three other papers: **Theorem 2** of `continuity.pdf`, the criterion for the
past on the line, **Theorem 2** of `hard-core.pdf`, the maximum for renewal processes, and **Theorem 1** of
`one-dependent.pdf`, the exact price of a few reads. Lean also proves both bounds for the supremum at range two in Theorem 1 of `hard-core.pdf`. The page of each paper says
which Lean files and programs belong to it.

### In the earlier papers

In `rates.pdf`, Lean checks **Theorem 2** from the Fourier coefficients
through the strict
inequality above. The entropy rates, the mutual information argument and
the sharp two-site threshold rely on written proofs. There was no
independent kernel replay. In `fresh-reads.pdf`, Lean checks Theorem 1 for bits
with unit weights and equal budgets (`Exact.exactFinite`, `upperExpected` and
`lowerExpected` in `FreshReads.lean`) and Lemma 6 for the rewards of Theorem 1
(`IntervalPacking.packing`). The rest is a written proof. The proofs in `common-words.pdf`,
`entropy-extremes.pdf`, `sine-variance.pdf`, `random-sampling.pdf`,
`pair-information.pdf`, `banded-history.pdf` and `short-memory.pdf` are written proofs only.

In `quasilocality.pdf`, the theorems have written proofs. Lean checks
the abstract real pairing argument in Lemma 5 under the stated recurrences,
first-order convergence, residual decay and window bounds. It does not
construct the finite convolution or prove the probabilistic conclusions.

The theorems in `odds.pdf` have written proofs. The paper is licensed
under CC BY 4.0 and the code in `odds/` under Apache 2.0.

A [Lean supplement](odds/README.md) checks parts of Lemma 4 and the
last implications in the sufficiency proof of Theorem 1 under explicit
hypotheses. It leaves the Fourier, projection and determinantal arguments
on paper. Run `lake env bash ../odds/check.sh` in the Mathlib checkout below.

## Reproduce the checks

The page of each current paper has its commands. The following is for the earlier papers.

For `odds.pdf` run `python3 -IB odds/plane.py` from this directory
with Python 3.9 or later. On a three-by-three square it checks 256
pairs of endpoint formulas and all 65,536 partial word and shell
assignments. The inequality is strict in 52,670 assignments.

For the quasi-locality paper run `python3 -IB exteriors.py` and `python3 -IB masks.py`
from this directory with Python 3.9 or later. These exact finite checks
cover seven eleven-site laws and three nine-site laws respectively.
Both scripts, the Lean module and its check script are licensed under
Apache 2.0. The Lean command below checks all six axiom reports.

From the repository root, with Git and Elan installed, use Lean and
Mathlib 4.37.1. The Mathlib checkout supplies the pinned Lean toolchain.

```sh
git clone --depth 1 --branch v4.37.1 https://github.com/leanprover-community/mathlib4.git mathlib4
cd mathlib4
git rev-parse HEAD
lake exe cache get
lake env lean -j1 ../Pair.lean
lake env lean -j1 ../FreshReads.lean
lake env lean -j1 ../IntervalPacking.lean
lake env bash ../check.sh
```

The expected commit is `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
`sine_check.py`, `pairs_check.py` and `banded_check.py` need NumPy; `enclose.py` and `reads_check.py` only the standard library.
`Pair.lean` prints the statement of `FLQ.counterexample` and the axioms of
that theorem, `FLQ.certificate`, `FLQ.modes` and `FLQ.positive`. Each
reports only `propext`, `Classical.choice` and `Quot.sound`. The other two files
print the axioms of their main theorems, with the same result.

To build a paper from the repository root with TeX Live 2025, run
`pdflatex -halt-on-error` three times on its `.tex` file.
The texts of `common-words`, `entropy-extremes`, `sine-variance`,
`random-sampling`, `pair-information`, `banded-history`, `short-memory`, `fresh-reads` and `quasilocality` are available under CC BY 4.0.

## Earlier papers

| Paper | Now part of |
| --- | --- |
| [Rényi entropy rates](rates.pdf) ([source](rates.tex), [Lean](Pair.lean)) | [Word probabilities](word-probabilities/) |
| [Common words with unequal sampling](common-words.pdf) ([source](common-words.tex)) | [Word probabilities](word-probabilities/) |
| [Random exponentials at critical density](random-sampling.pdf) ([source](random-sampling.tex)) | [Word probabilities](word-probabilities/) |
| [Pair information of determinantal processes](pair-information.pdf) ([source](pair-information.tex), [check](pairs_check.py)) | [Pairs and entropy](pairs-entropy/) |
| [Entropy extremes for a prescribed value distribution](entropy-extremes.pdf) ([source](entropy-extremes.tex)) | [Pairs and entropy](pairs-entropy/) |
| [The sine process maximizes entropy](sine-variance.pdf) ([source](sine-variance.tex), [check](sine_check.py)) | [Pairs and entropy](pairs-entropy/) |
| [A sharp cut-rank bound for determinantal prediction](separators.pdf) ([source](separators.tex)) | [Cut ranks](cut-ranks/) |
| [Determinantal prediction with prescribed cut ranks](cut-profile.pdf) ([source](cut-profile.tex), [check](profile_check.py)) | [Cut ranks](cut-ranks/) |
| [Circuits and prediction for determinantal projections](port-circuits.pdf) ([source](port-circuits.tex)) | [Cut ranks](cut-ranks/) |
| [The remote past of a stationary determinantal process](remote-past.pdf) ([source](remote-past.tex), [Lean](lean-remote-past/), [check](past_check.py)) | [Continuity](continuity/) |
| [When is determinantal prediction continuous?](odds.pdf), earlier edition ([source](odds.tex), [Lean](odds/), [check](odds/plane.py)) | [Continuity](continuity/) |
| [Finite-range determinantal processes on the line are quasi-local](quasilocality.pdf) ([source](quasilocality.tex), [Lean](SpectralSeparation.lean), [two](exteriors.py) [checks](masks.py)) | [Continuity](continuity/) |
| [Finite range forgets exponentially fast](banded-history.pdf) ([source](banded-history.tex), [check](banded_check.py)) | [Finite range](bandwidth/) |
| [How bandwidth controls determinantal prediction](bandwidth-scale.pdf) ([source](bandwidth-scale.tex), [Lean](bandwidth/Proof.md)) | [Finite range](bandwidth/) |
| [Density bounds for finitely dependent hard-core processes](density/density.pdf) ([page](density/)) | [Hard-core processes](hard-core/) |
| [The densest two-dependent hard-core renewal process](renewal.pdf) ([source](renewal.tex), [page](renewal/)) | [Hard-core processes](hard-core/) |
| [Predicting one-dependent bits with a short memory](short-memory.pdf) ([source](short-memory.tex), [check](enclose.py)) | [One-dependent sequences](one-dependent/) |
| [The exact price of predicting from a few fresh reads](fresh-reads.pdf) ([source](fresh-reads.tex), [Lean](FreshReads.lean), [check](reads_check.py)) | [One-dependent sequences](one-dependent/) |

### Rényi entropy rates of stationary determinantal processes

The one-sided Rényi dimension exists for every measurable symbol with values
in [0, 1] and every real order *q* > 1. Yet the proposed inequality for
finite determinant moments can fail on just two sites. These answer
Remarks 1.3 and 1.4 of [Fan, Liao and Qiu](https://doi.org/10.1016/j.spa.2022.05.009).

[Read the paper (PDF, 7 pages)](rates.pdf) · [LaTeX source](rates.tex) · [Lean proof of Theorem 2](Pair.lean)

#### Two sites suffice

Take *h(t)* = 1/4 + cos(2π*t*)/5 and *q* = 101/100. Raise each entry in a
row to the power *q*, then average the four results.

| Determinants | ++ | +− | −+ | −− |
| --- | ---: | ---: | ---: | ---: |
| Two sites together | 621/400 | 379/400 | 379/400 | 221/400 |
| Product of single sites | 25/16 | 15/16 | 15/16 | 9/16 |

The first average exceeds the second by more than 1/4,000,000.
The known inequality for integer orders remains intact.

The limit survives because a block comparison can tolerate a small error
per site. Independent bit flips control the cost of cutting the kernel
into cubes. For each fixed symbol, the resulting entropy rates exist in
every lattice dimension, uniformly in order on each interval [*a*, ∞]
with *a* > 0.

### Random frequencies and likely words

Choose each point of the lattice independently with probability *t*, and let
*E* be a fixed measurable subset of the torus. Almost surely the exponentials
with the chosen frequencies are complete in *L*²(*E*) if and only if *t* is at
least the measure of *E*. Equality is allowed. It follows that a determinantal
process with symbol *f* has about exp(*MN*) words of length *N* whose
probability is not smaller than exponential. Here *M* is the maximum of the
binary entropy between the measures of {*f* = 1} and {*f* > 0}. It is also the
limit of the Rényi entropy rates as the order decreases to 0.

### Common words along determinantal processes

Choose *k* starting points, each from its own list, and look for the longest
word that can be read at all of them. If the lists have sizes about
*n*^*a*₁, …, *n*^*a*ₖ, the longest word has length about *C* log *n*. The
constant is an explicit minimum over real Rényi orders between 1 and *k*. The
lists may lie in the same realization, and no mixing is assumed.
Convergence holds in probability. The paper gives a condition for almost sure
convergence and shows by example that it can fail without one. It compares the
result with earlier work on sequence matching in Section 7.

### Pair information

Let *D* measure how far a finite determinantal process is from independent
bits with the same means (relative entropy), and let *I*₂ be the sum of the
mutual informations of all pairs. Then
*I*₂ ≤ *D* ≤ *C* *I*₂ (1 + log₊(*s*/*I*₂)), where *s* is the sum of the
variances of the bits and *C* is an absolute constant. The kernel is any
Hermitian matrix between 0 and *I*, of any size. The constant 1 on the left
is best possible, and the logarithm on the right cannot be omitted.

### Entropy extremes

A function *f* on the torus with values in [0, 1] defines a determinantal
process. [Lyons and Steif](https://arxiv.org/abs/math/0204324) (Question 9.3)
asked which rearrangements of *f* have the largest and the smallest entropy.
The supremum is the entropy of independent bits, attained only by constants.
A sequence of rearrangements approaches it exactly if its largest nonzero
Fourier coefficient tends to 0. Near a constant, the smallest entropy belongs
to indicators of intervals pulled back by a character. The minimum among
indicator functions themselves remains open.

### The sine process

Let *V*ⱼ be the variance of the number of ones among *j* consecutive bits of
a stationary process. The entropy per bit is at most
*V*₁ log π + Σ *V*ⱼ log(*j*²/(*j*² − 1)), where the sum starts at *j* = 2.
Equality holds for the discrete sine process of the same density, and
processes close to equality are close to it. This gives its entropy as an
explicit series, 0.54419… nats per bit at density 1/2.

### The remote past

This section is about [this paper](remote-past.pdf). On the integer line, the prediction of the next bit has a version continuous
at almost every past exactly when both *f* and 1 − *f* have positive geometric
means, apart from the two deterministic laws. In that case the entropy lower
bounds from extreme continuations converge. In higher dimensions we give
finite entropy bounds by packing cubes. In the plane the effect of forcing
the remote past can disappear when the order of the coordinates changes.
See [Lyons and Steif, Questions 9.4, 9.6 and 9.8](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=53).

Run `python3 -IB past_check.py` with Python 3.9 or later. This checks 56
conditioned laws on finite blocks using exact arithmetic. The [Lean supplement](lean-remote-past/) proves the bound on mean prediction
width in Theorem 1 and its convergence to zero, assuming the stated properties
of the forecasts. The determinantal inputs, almost sure continuity criterion
and entropy assertions have written proofs. The article is available under
CC BY 4.0 and the code under Apache 2.0.

### Conditional probabilities and distant observations

Reveal a word around a missing bit. How far apart can the predictions be
if you change everything beyond the word? For stationary determinantal
processes of finite range on the line, that spread tends to zero uniformly.
Its mean over the inner word decays exponentially even if you may erase
any of the observations. For the symbol (1 + cos θ)/2, the largest spread
over words of radius *n* is exactly 1/(2*n* + 1) for two sides and
1/(4*n* + 2) for the past.

These are sufficient conditions in [Lyons and Steif, Question 9.8](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=54).
Theorem 7 of the [paper](quasilocality.pdf) also proves continuity for any observation set on the integer
lattice in any dimension if the symbol and its complement are comparable
to isolated positive powers of distance near finitely many contacts and
are bounded away from zero elsewhere. The exponential estimate is for
finite range on the line. The paper gives no classification for general symbols.

### Continuity given every other bit

[When is determinantal prediction continuous?](odds.pdf) treats the
full-exterior parts of Question 9.8 in every lattice dimension. Except
for deterministic laws, almost sure continuity is equivalent to the
strong full K test of Lyons and Steif. Some nonzero trigonometric
polynomial *h* must make |*h*|²/(*f*(1 − *f*)) integrable. Everywhere
continuity has two tests on sets of Fourier frequencies. Both kinds
of continuity pass to each fixed observation set.

For smooth symbols on the line the two properties coincide. In the plane
the kernel with symbol (1 − cos *x* − cos *y*)²/16 has range two.
Prediction is continuous almost surely, yet every finite window of
zeros along the horizontal axis and ones off it leaves a spread of
at least 1/64 at the origin.

### Finite range

This section is about [this paper](banded-history.pdf). If the Hermitian kernel vanishes at distances larger than *b*, predicting a
coordinate from the last *w* ones instead of the whole past costs at most
(1 − 1/(40*b*²))^⌊*w*/2*b*⌋ nats. Nothing is assumed about the spectrum. The
conditional mutual information of two blocks, given *w* coordinates between
them, decays exponentially in *w* as well, for blocks of any lengths. The
example cos²(π*x*) shows that the exponential order cannot be improved.

The [bandwidth paper](bandwidth-scale.pdf) improves the exponent to order 1/*b*² per site and gives matching finite examples on that scale. The matrix argument in Section 8 uses the midpoint case of the [quantum skew divergence bound](https://arxiv.org/abs/1304.5935) of Audenaert, applied to matrices of equal trace after normalization.

### Short memory

This section is about [this paper](short-memory.pdf). A stationary sequence of bits is one-dependent if its past and its future
are independent once one bit is left out. How much is lost if one predicts
the next bit from the last *w* bits instead of the whole past? For sequences
in which each bit is a function of two neighbouring independent variables,
the worst loss is (*C* + O(*w*^(−1/2)))/(*w* + 2) with *C* = 0.345897….
Every stationary one-dependent sequence of bits has loss at most
0.7923/(2⌊(*w* + 2)/2⌋). `enclose.py` encloses the constant *C* in rational
arithmetic with the Python standard library.

### Fresh reads

This section is about [this paper](fresh-reads.pdf). A predictor knows the law of a random word and guesses its symbols one after
the other. It keeps no memory. Before each guess it may read a few earlier
symbols, chosen adaptively. How much does it lose in total against a predictor
that sees the whole past? If the two sides of every single site are independent,
the largest possible weighted loss is the largest total weight of disjoint
intervals, times the entropy of one symbol. Site *i* with *w* reads owns the
*w* + 2 sites that end at *i*. For equal budgets on *n* sites this is
⌊*n*/(*w* + 2)⌋ symbols. The paper also describes the convex hull of all loss
profiles, and treats laws in which a bounded amount of information crosses
every cut.

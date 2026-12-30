# Lean proofs for merged chains, a quadratic system, moving averages and ruin

The following declarations accompany [the paper](../markov-and-ruin.pdf). The formalization covers results in all four sections. The scope of each proof is given below.

| Section | Lean declaration | What is proved |
|---|---|---|
| 2 | [Merged.main](Markov.lean) | For every finite stochastic matrix, real cost, nonempty set of states and initial state, some representative gives a merged cost at most the original cost and some representative gives one at least as large. The representatives may differ. |
| 3 | [Quadratic.main](Markov.lean) | With all six off-diagonal entries positive, there is exactly one nonzero nonnegative solution. It is positive. Iteration converges from sufficiently close positive starting points. |
| 4 | [Innovations.main](Joint.lean) | Strict stationarity of the moving average is equivalent to strict stationarity of the innovations. The proof also gives the covariance criterion and uniform recovery in mean square. |
| 5 | [Ruin.survival_bound, Ruin.subcritical and Ruin.ruin](Markov.lean) | An exponential upper bound on survival, certain ruin and a finite positive exponential moment of the ruin time. |

## Conventions and scope

The chain uses expected average costs. The merged recursion redirects every visit to the chosen representative, including an initial visit. The iteration result gives local convergence only. The four-variable example lies outside the formalization.

In [Stationarity.lean](Stationarity.lean) and [Joint.lean](Joint.lean), the innovations are pairwise orthogonal real random variables in L². For centered variables their inner products are covariances. The coefficients are the coordinates of a Hilbert space vector in an integer-indexed orthonormal basis. There is a first nonzero coefficient, and the sum defining each observation converges in L². Strict stationarity compares the joint laws at every finite list of times. Recovery uses finite linear combinations with the same coefficients and the same error bound for all times.

The ruin proof uses independent identically distributed nonnegative claims and a lower bound on the upper tail that includes the Pareto mixture. The sharp rates, conditional selection of the average claim and small-mixture limit are outside these files.

## Reproduce

From this directory, run `lake exe cache get` and then `lake build Joint`. The package pins Lean 4.37.1 and the mathlib revision in `lake-manifest.json`. Joint imports Stationarity, which imports Markov. The 24 [axiom reports](axioms.txt) list only `propext`, `Classical.choice` and `Quot.sound`.

AI systems developed the Lean proofs under Sinity’s direction.

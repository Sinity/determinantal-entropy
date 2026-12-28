# Theorem 1 of “How much memory does a one-dependent sequence need?” in Lean

[Paper](../../one-dependent.pdf) · [TeX](../../one-dependent.tex) · [Definitions](WeightedReads/Statement.lean) · [Theorem](WeightedReads/Main.lean) · [Check](check.sh)

Sinity, 28 December 2026. AI systems developed the arguments, the formal
proof and this text under Sinity’s direction. No independent human review.

Lean proves Theorem 1 in full: for every finite alphabet with q ≥ 2 symbols,
all budgets, all real weights and all one-dependent laws. No hypothesis is left
open. It was Theorem 1 of “The exact price of predicting from a few fresh reads”.
The comments in the files use the numbers of that paper. Its Lemmas 4 to 7 are
now Lemmas 10 to 13, and its D_i is now V_i.

```lean
theorem weighted [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hq : 2 ≤ Fintype.card α) (w : Fin n → ℕ) (c : Fin n → ℝ) :
    ∃ m : ℝ, IsGreatest {s | ∃ S, Family w S ∧ ∑ i ∈ S, c i = s} m ∧
      IsGreatest {v | ∃ p : PMF (Fin n → α), OneDependent p ∧ ∑ i, c i * excess p i (w i) = v}
        (Real.logb 2 (Fintype.card α) * m)
```

The first part says that m is the largest total weight of an admissible set
of sites. The second part says that the largest weighted excess over all
one-dependent laws is log₂ q · m, and that some law attains it.

## The definitions

They are all in `WeightedReads/Statement.lean`. Lean counts sites from 0, so
its site i is site i + 1 of the paper.

| In the paper | In Lean |
| --- | --- |
| Random word over q symbols, given by its law | `p : PMF (Fin n → α)` with a finite type `α` of q elements |
| One-dependent law | `OneDependent p`. For every site, the symbols before it and those after it are independent in the sense of Mathlib’s `IndepFun` |
| Predictor with at most w reads | `Predictor α i w`. It states a forecast, or reads any earlier site and continues depending on the symbol, or makes a random choice of its own and continues |
| Forecast and its price | A `PMF α`. A true symbol with forecast probability x costs −log₂ x, and ∞ if x = 0 |
| Least expected loss | `leastLoss p i w`, an infimum over all these predictors |
| H(X_i ∣ X_1, …, X_{i−1}) | `condEntropy p (Set.Iio i) i` |
| R_i(w) | `excess p i w`, the difference of the last two |
| Admissible set S | `Family w S`. The interval `[i - w i - 1, i]` of every i in S fits into the word, and these intervals are pairwise disjoint |
| V_i | `value w c i` |

## Scope

| In the paper | In Lean | |
| --- | --- | --- |
| Theorem 1 | `weighted` | complete |
| Value for equal budgets and unit weights | `equal_budgets`, `equal_budgets_bits` | complete |
| Recursion for V_i, example 6 log₂ q | `weighted_value`, `value_example` | complete |
| Section 1: R_i(w) is nonnegative, nonincreasing, and 0 with the whole past | `excess_nonneg`, `excess_antitone`, `excess_eq_zero` | complete, for every law |
| The least loss with the whole past is the conditional entropy | `leastLoss_whole`, `excess_eq_sub` | complete, for every law |
| A best predictor exists | `leastLoss_attained` | complete, for every law |
| Random choices from any probability space do not help | `leastLoss_le_seed` | complete, for every law |
| Lemma 10: the last w symbols are the best reads | `leastLoss_window` | complete, without the formula for r_ab |
| Lemma 11 | `load` | for one budget at each site |
| Lemma 12 | `IntervalPacking.packing` | for the rewards in Theorem 1 |
| Lemma 13 | `exists_law` | the excess for the given budgets |
| All other results of the paper | – | not in this project |

The older file [FreshReads.lean](../FreshReads.lean) treats bits with unit weights
and one common budget. Its lower bound allows more than forecasts there: a
predictor may state any two finite losses with sum at least 2. This statement
does not follow from the theorem here.

## Reproduce

With Git and Elan installed, run here

```sh
lake exe cache get
lake env bash check.sh
```

The script checks the pins and the checksums, compiles all modules from source
in a new directory, compares the statements and the axiom reports with
`audit.txt`, and checks the modules again with `leanchecker`. It needs about
one minute on one core. It also runs from a Mathlib checkout at
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with Lean 4.37.1, as `lake env bash PATH/TO/check.sh`. Every report lists exactly `propext`,
`Classical.choice` and `Quot.sound`.

Text CC BY 4.0. Code Apache 2.0.

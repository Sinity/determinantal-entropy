-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Theorem 1 of "The exact price of predicting from a few fresh reads"

This file contains only the definitions. A word has `n` symbols from a finite alphabet `α`, and its
law is a `PMF` on `Fin n → α`. Sites are counted from `0`, so site `i` here is site `i + 1` of the
paper. Entropies and losses are in bits. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace WeightedReads

variable {α : Type*} {n : ℕ}

/-- What the forecast `f` pays if the true symbol is `a`: `-log₂ (f a)`, and `∞` if `f a = 0`. -/
def cost (f : PMF α) (a : α) : ℝ≥0∞ :=
  if f a = 0 then ∞ else ENNReal.ofReal (-Real.logb 2 (f a).toReal)

/-- A predictor at site `i` that may still read `w` earlier symbols. It states its forecast, or it
reads an earlier site and continues depending on the answer, or it makes a random choice of its own.
A random choice can be made at any time, so it can depend on all answers so far. -/
inductive Predictor (α : Type*) {n : ℕ} (i : Fin n) : ℕ → Type _
  | guess {w : ℕ} (f : PMF α) : Predictor α i w
  | read {w : ℕ} (j : Fin n) (early : j < i) (next : α → Predictor α i w) : Predictor α i (w + 1)
  | toss {w : ℕ} {ι : Type} (coin : PMF ι) (next : ι → Predictor α i w) : Predictor α i w

/-- The loss on the word `x`, averaged over the predictor's own random choices. -/
def Predictor.loss {i : Fin n} : {w : ℕ} → Predictor α i w → (Fin n → α) → ℝ≥0∞
  | _, .guess f, x => cost f (x i)
  | _, .read j _ next, x => (next (x j)).loss x
  | _, .toss coin next, x => ∑' k, coin k * (next k).loss x

/-- The expected loss for a random word with law `p`. -/
def expectedLoss (p : PMF (Fin n → α)) {i : Fin n} {w : ℕ} (t : Predictor α i w) : ℝ≥0∞ :=
  ∑' x, p x * t.loss x

/-- The least expected loss at site `i` with at most `w` reads. The predictor may depend on `p`. -/
def leastLoss (p : PMF (Fin n → α)) (i : Fin n) (w : ℕ) : ℝ≥0∞ :=
  ⨅ t : Predictor α i w, expectedLoss p t

/-- The probability that the random word agrees with `x` at all sites in `s`. -/
def agree (p : PMF (Fin n → α)) (s : Set (Fin n)) (x : Fin n → α) : ℝ :=
  (p.toOuterMeasure {y | ∀ j ∈ s, y j = x j}).toReal

/-- The conditional entropy `H(X_i ∣ X_j, j ∈ s)`. -/
def condEntropy [Fintype α] (p : PMF (Fin n → α)) (s : Set (Fin n)) (i : Fin n) : ℝ :=
  ∑ x, (p x).toReal * -Real.logb 2 (agree p (insert i s) x / agree p s x)

/-- The excess `R_i(w)`: the least expected loss with `w` reads minus the one with the whole past. -/
def excess [Fintype α] (p : PMF (Fin n → α)) (i : Fin n) (w : ℕ) : ℝ :=
  (leastLoss p i w).toReal - condEntropy p (Set.Iio i) i

/-- One-dependence: for every site `j` the symbols before `j` and those after `j` are independent. -/
def OneDependent [MeasurableSpace α] (p : PMF (Fin n → α)) : Prop :=
  ∀ j : Fin n, IndepFun (fun x (k : Set.Iio j) => x k) (fun x (k : Set.Ioi j) => x k) p.toMeasure

/-- The sets `S` of sites in the theorem. Site `i` owns the interval `[i - w i - 1, i]` of `w i + 2`
sites. It has to fit into the word, and the intervals of different sites in `S` are disjoint. -/
def Family (w : Fin n → ℕ) (S : Finset (Fin n)) : Prop :=
  (∀ i ∈ S, w i + 1 ≤ i) ∧
    (S : Set (Fin n)).PairwiseDisjoint fun i => Set.Icc ((i : ℕ) - (w i + 1)) i

/-- The recursion after the theorem. `value w c i` is the number `D_i` of the paper. The interval that
ends at the last of the first `i + 1` sites leaves `i - (w i + 1)` sites before it. -/
def value (w : ℕ → ℕ) (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 =>
    if w i + 1 ≤ i then max (value w c i) (c i + value w c (i - (w i + 1))) else value w c i

end WeightedReads

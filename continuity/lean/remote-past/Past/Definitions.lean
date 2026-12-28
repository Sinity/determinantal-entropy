-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.ConditionalProbability

/-! # Definitions used in the statement of the main theorem

A configuration is a function ω : ℤ → Bool, with `true` for an occupied site, a one. The strict past
of the origin is the set of negative integers. All logarithms are natural. -/
noncomputable section
namespace Past
open MeasureTheory
open AddCircle (haarAddCircle)

/-! ## The process -/

/-- A measurable function on the circle ℝ/ℤ with values in [0,1]. -/
structure Symbol where
  f : UnitAddCircle → ℝ
  meas : Measurable f
  nonneg : ∀ t, 0 ≤ f t
  le_one : ∀ t, f t ≤ 1

/-- K(i,j) is the Fourier coefficient ∫ f(t) exp(-2πi(i-j)t) dt. -/
def Symbol.kernel (s : Symbol) (i j : ℤ) : ℂ :=
  AddCircle.fourierCoeff (fun t => (s.f t : ℂ)) (i - j)

/-- μ is a probability measure and all sites of a finite set S are occupied with probability
    det [K(i,j)], i, j ∈ S. -/
structure IsDPP {V : Type} [DecidableEq V] (μ : Measure (V → Bool)) (K : V → V → ℂ) : Prop where
  prob : IsProbabilityMeasure μ
  minors : ∀ S : Finset V,
    (μ.real {ω | ∀ i ∈ S, ω i = true} : ℂ) = (Matrix.of fun i j : S => K i.1 j.1).det

open Classical in
/-- The geometric mean exp ∫ log g of a function with values in [0,1]. It is 0 when ∫ log g = -∞,
    that is when g vanishes on a set of positive measure or log g is not integrable.
    `Symbol.tendsto_GM` identifies it with the limit of exp ∫ log max(g,d) as d → 0. -/
def GM (g : UnitAddCircle → ℝ) : ℝ :=
  if (∀ᵐ t ∂haarAddCircle, 0 < g t) ∧ Integrable (fun t => Real.log (g t)) haarAddCircle
  then Real.exp (∫ t, Real.log (g t) ∂haarAddCircle) else 0

/-! ## The conditional probability given the whole past -/

/-- The strict past of the origin. -/
def past (ω : ℤ → Bool) : Set.Iio (0:ℤ) → Bool := fun i => ω i

/-- The bit at the origin as a real function. -/
def bit : (ℤ → Bool) → ℝ := Set.indicator {ω | ω 0 = true} 1

/-- G is a version of the conditional probability of X₀ = 1 given the strict past: a measurable
    function of the past that agrees almost surely with the conditional expectation. -/
structure IsVersion (μ : Measure (ℤ → Bool)) (G : (Set.Iio (0:ℤ) → Bool) → ℝ) : Prop where
  meas : Measurable G
  ae_eq : (fun ω => G (past ω)) =ᵐ[μ] μ[bit | MeasurableSpace.comap past inferInstance]

/-! ## Extreme continuations of a word -/

/-- The word ω is seen on S and the bit z at every site of E. -/
def seen (S E : Finset ℤ) (z : Bool) (ω : ℤ → Bool) : Set (ℤ → Bool) :=
  {η | (∀ i ∈ S, η i = ω i) ∧ ∀ i ∈ E, η i = z}

/-- P(X₀ = 1 | X_S = ω_S, X_E = z). -/
def forced (μ : Measure (ℤ → Bool)) (S E : Finset ℤ) (z : Bool) (ω : ℤ → Bool) : ℝ :=
  (ProbabilityTheory.cond μ (seen S E z ω)).real {η | η 0 = true}

/-- L_S(ω), the infimum of P(X₀ = 1 | X_S = ω_S, X_E = 1) over finite sets E of the past outside S. -/
def lower (μ : Measure (ℤ → Bool)) (S : Finset ℤ) (ω : ℤ → Bool) : ℝ :=
  ⨅ E : {E : Finset ℤ // ∀ i ∈ E, i < 0 ∧ i ∉ S}, forced μ S E true ω

/-- U_S(ω), the supremum of P(X₀ = 1 | X_S = ω_S, X_E = 0) over finite sets E of the past outside S. -/
def upper (μ : Measure (ℤ → Bool)) (S : Finset ℤ) (ω : ℤ → Bool) : ℝ :=
  ⨆ E : {E : Finset ℤ // ∀ i ∈ E, i < 0 ∧ i ∉ S}, forced μ S E false ω

/-- The n most recent sites -n, …, -1. -/
def recent (n : ℕ) : Finset ℤ := Finset.Ico (-(n:ℤ)) 0

/-- The mean spread E(U - L) of the two extreme predictions after the n most recent bits. -/
def spread (μ : Measure (ℤ → Bool)) (n : ℕ) : ℝ :=
  ∫ ω, (upper μ (recent n) ω - lower μ (recent n) ω) ∂μ

/-! ## Entropy -/

/-- The probability of the word w at the sites 0, …, n - 1. -/
def wordProb (μ : Measure (ℤ → Bool)) {n : ℕ} (w : Fin n → Bool) : ℝ :=
  μ.real {ω | ∀ i : Fin n, ω (i : ℤ) = w i}

/-- The probability of n consecutive copies of the bit z. -/
def runProb (μ : Measure (ℤ → Bool)) (n : ℕ) (z : Bool) : ℝ := wordProb μ fun _ : Fin n => z

/-- Shannon entropy of n consecutive bits. -/
def blockEntropy (μ : Measure (ℤ → Bool)) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Bool, Real.negMulLog (wordProb μ w)

/-- E min(h(L), h(U)) after the n most recent bits, where h(t) = -t log t - (1-t) log(1-t). -/
def lowerBound (μ : Measure (ℤ → Bool)) (n : ℕ) : ℝ :=
  ∫ ω, min (Real.binEntropy (lower μ (recent n) ω)) (Real.binEntropy (upper μ (recent n) ω)) ∂μ

/-- E h(p) for the ordinary prediction p = P(X₀ = 1 | n most recent bits). -/
def upperBound (μ : Measure (ℤ → Bool)) (n : ℕ) : ℝ :=
  ∫ ω, Real.binEntropy (forced μ (recent n) ∅ true ω) ∂μ

end Past

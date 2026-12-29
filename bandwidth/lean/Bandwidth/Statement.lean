-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # How far back must one look: the theorem on one site

Statement of the first theorem (label `worst`) of "How far back must one look? Determinantal
processes of finite range", bandwidth/bandwidth.tex at commit 4694fc02. A finite interval of n
integers is `Fin n`, a configuration is a function `Fin n → Bool` with `true` for a one, and all
logarithms are natural. -/
noncomputable section
namespace Bandwidth
open MeasureTheory Real
open scoped ComplexOrder

/-- A Hermitian matrix with 0 ≤ K ≤ I and K i j = 0 for |i - j| > b. -/
structure IsKernel (b : ℕ) {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) : Prop where
  pos : K.PosSemidef
  co : (1 - K).PosSemidef
  range : ∀ i j : Fin n, (b : ℤ) < |(i : ℤ) - j| → K i j = 0

/-- μ is the law of the determinantal process with kernel K: a probability measure for which all
    sites of S are ones with probability det [K i j], i, j ∈ S. -/
structure IsDPP {n : ℕ} (μ : Measure (Fin n → Bool)) (K : Matrix (Fin n) (Fin n) ℂ) : Prop where
  prob : IsProbabilityMeasure μ
  minors : ∀ S : Finset (Fin n), (μ.real {x | ∀ i ∈ S, x i = true} : ℂ) =
    (K.submatrix (Subtype.val : S → Fin n) Subtype.val).det

/-- The Shannon entropy H(X_S) of the bits on S. -/
def entropy {n : ℕ} (μ : Measure (Fin n → Bool)) (S : Finset (Fin n)) : ℝ :=
  ∑ s : S → Bool, negMulLog (μ.real {x | ∀ i : S, x i = s i})

/-- H(X_i | X_S) = H(X_i, X_S) - H(X_S). -/
def condEntropy {n : ℕ} (μ : Measure (Fin n → Bool)) (i : Fin n) (S : Finset (Fin n)) : ℝ :=
  entropy μ (insert i S) - entropy μ S

/-- The loss H(X_i | X_{i-w}, …, X_{i-1}) - H(X_i | X_j, j < i). Sites outside the interval are
    left out. -/
def loss {n : ℕ} (μ : Measure (Fin n → Bool)) (i : Fin n) (w : ℕ) : ℝ :=
  condEntropy μ i {j | j < i ∧ (i : ℕ) ≤ j + w} - condEntropy μ i {j | j < i}

/-- The losses for all intervals, all kernels of range b and all sites. -/
def losses (b w : ℕ) : Set ℝ :=
  {r | ∃ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℂ) (μ : Measure (Fin n → Bool)) (i : Fin n),
    IsKernel b K ∧ IsDPP μ K ∧ r = loss μ i w}

/-- The losses for real orthogonal projections of range b. -/
def projectionLosses (b w : ℕ) : Set ℝ :=
  {r | ∃ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (μ : Measure (Fin n → Bool)) (i : Fin n),
    Q.transpose = Q ∧ Q * Q = Q ∧ IsKernel b (Q.map Complex.ofReal) ∧
    IsDPP μ (Q.map Complex.ofReal) ∧ r = loss μ i w}

/-- L_b(w), the largest loss. -/
def L (b w : ℕ) : ℝ := sSup (losses b w)

/-- ρ_m = (1 + 1/(4m))^(-1/2). -/
def ρ (m : ℕ) : ℝ := (1 + 1 / (4 * (m : ℝ))) ^ (-(1 / 2) : ℝ)

/-- The upper bounds in (1). The first clause says that the supremum L_b(w) is over a bounded
    nonempty set. In Lean `w / b` between natural numbers is the integer part. -/
def Upper : Prop := ∀ b w : ℕ, 1 ≤ b →
  IsLUB (losses b w) (L b w) ∧
  L b w ≤ min (log 2) (√2 * ρ b ^ (w / b)) ∧
  min (log 2) (√2 * ρ b ^ (w / b)) ≤ √(5 / 2) * exp (-(w : ℝ) / (10 * (b : ℝ) ^ 2))

/-- The lower bound (2) by real orthogonal projections, with k = ⌊(b+1)/4⌋. -/
def LowerProjection : Prop := ∀ b w k : ℕ, 3 ≤ b → k = (b + 1) / 4 →
  ∃ r ∈ projectionLosses b w, log 2 * ((k : ℝ) / (k + 3)) ^ ⌈(w : ℝ) / (2 * k)⌉₊ ≤ r

/-- The lower bound in (1). -/
def Lower : Prop := ∀ b w : ℕ, 1 ≤ b →
  1 / 32 * exp (-54 * (w : ℝ) / (b : ℝ) ^ 2) ≤ L b w

/-- The theorem on one site. -/
def OneSite : Prop := Upper ∧ LowerProjection ∧ Lower

end Bandwidth

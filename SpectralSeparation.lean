-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Separation by iterated commutators

Use the real inner product (real part for complex sequences). V is the ambient
additive group of sequences, E the energy space, e its inclusion. H acts on V
and L on E. C j n denotes the commutator of order j at cutoff scale n.
The scalar test B j n x y denotes the pairing of x with C j n y.
Only finite tests are required: no pairing of arbitrary elements of V.
-/

namespace SpectralSeparation
open Filter
open scoped Topology RealInnerProductSpace

variable {V E : Type*} [AddCommGroup V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two recurrences express the same commutation on vectors and on
matrix coefficients, moving H to the left by self-adjointness in the latter. -/
structure Tests (V E : Type*) [AddCommGroup V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  e : E →+ V
  H : V →+ V
  L : E →L[ℝ] E
  C : ℕ → ℕ → V →+ E
  B : ℕ → ℕ → V →+ V →+ ℝ
  start : ∀ n x y, B 0 n x y = B 0 n y x
  step : ∀ j n x, C (j+1) n x = L (C j n x) - C j n (H x)
  move : ∀ j n x y, B (j+1) n x y = B j n (H x) y - B j n x (H y)
  test : ∀ j n u y, B j n (e u) y = ⟪u, C j n y⟫

namespace Tests
variable (T : Tests V E)

theorem swap (j n : ℕ) (x y : V) :
    T.B j n x y = (-1 : ℝ)^j * T.B j n y x := by
  induction j generalizing x y with
  | zero => simpa using T.start n x y
  | succ j ih =>
    rw [T.move, T.move, ih (T.H x) y, ih x (T.H y), pow_succ]
    ring

/-- Exact separation at spectral values 0 and 1, with residuals u and v. -/
theorem split {a b : V} {u v : E} (ha : T.H a = T.e u) (hb : T.H b = b - T.e v)
    (j n : ℕ) :
    T.B j n b a = T.B (j+1) n b a + ⟪v, T.C j n a⟫ +
      (-1 : ℝ)^j * ⟪u, T.C j n b⟫ := by
  rw [T.move, ha, hb, map_sub, AddMonoidHom.sub_apply, T.test, T.swap j n b (T.e u),
    T.test]
  ring

/-- Positive orders tend strongly to zero on the two generalized vectors.
Only the residuals themselves need decay on E. -/
theorem strong {a b : V} {u v : E} (ha : T.H a = T.e u) (hb : T.H b = b - T.e v)
    (firstA : Tendsto (fun n => T.C 1 n a) atTop (𝓝 0))
    (firstB : Tendsto (fun n => T.C 1 n b) atTop (𝓝 0))
    (du : ∀ j, Tendsto (fun n => T.C (j+1) n (T.e u)) atTop (𝓝 0))
    (dv : ∀ j, Tendsto (fun n => T.C (j+1) n (T.e v)) atTop (𝓝 0))
    (k : ℕ) :
    Tendsto (fun n => T.C (k+1) n a) atTop (𝓝 0) ∧
    Tendsto (fun n => T.C (k+1) n b) atTop (𝓝 0) := by
  induction k with
  | zero => exact ⟨firstA, firstB⟩
  | succ k ih =>
    have hL := T.L.continuous.tendsto (0 : E)
    constructor
    · simp_rw [T.step (k+1), ha]
      simpa using (hL.comp ih.1).sub (du k)
    · simp_rw [T.step (k+1), hb, map_sub]
      simpa using (hL.comp ih.2).sub (ih.2.sub (dv k))

/-- Iterate backwards from any fixed positive order whose tail vanishes. -/
theorem descend {a b : V} {u v : E} (ha : T.H a = T.e u) (hb : T.H b = b - T.e v)
    (hs : ∀ k, Tendsto (fun n => T.C (k+1) n a) atTop (𝓝 0) ∧
      Tendsto (fun n => T.C (k+1) n b) atTop (𝓝 0))
    (k : ℕ) (tail : Tendsto (fun n => T.B (k+1) n b a) atTop (𝓝 0)) :
    Tendsto (fun n => T.B 1 n b a) atTop (𝓝 0) := by
  induction k with
  | zero => exact tail
  | succ k ih =>
    apply ih
    have h₁ := (tendsto_const_nhds (x := v)).inner (𝕜 := ℝ) (hs k).1
    have h₂ := (tendsto_const_nhds (x := u)).inner (𝕜 := ℝ) (hs k).2
    simp_rw [T.split ha hb (k+1)]
    simpa using (tail.add h₁).add (h₂.const_mul ((-1 : ℝ)^(k+1)))

/-- Exact telescope. For k = 0 the remainder is the original test. -/
theorem telescope {a b : V} {u v : E} (ha : T.H a = T.e u) (hb : T.H b = b - T.e v)
    (k n : ℕ) :
    T.B 1 n b a = T.B (k+1) n b a +
      ∑ i ∈ Finset.range k, (⟪v, T.C (i+1) n a⟫ +
        (-1 : ℝ)^(i+1) * ⟪u, T.C (i+1) n b⟫) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, T.split ha hb (k+1)]
    ring

#print axioms telescope

/-- A terminal estimate for finite windows. The product of the local norms
may grow as power k, while the operator gains k+1 inverse powers. -/
theorem window {a b : V} (k : ℕ) (x y : ℕ → E) (D : ℕ → E →L[ℝ] E)
    (M A : ℝ) (hM : 0 ≤ M)
    (localize : ∀ᶠ n in atTop, T.B (k+1) n b a = ⟪y n, D n (x n)⟫)
    (growth : ∀ᶠ n in atTop, ‖y n‖ * ‖x n‖ ≤ M * ((n : ℝ)+1)^k)
    (decay : ∀ᶠ n in atTop, ‖D n‖ ≤ A / ((n : ℝ)+1)^(k+1)) :
    Tendsto (fun n => T.B (k+1) n b a) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => M * A * (1 / ((n : ℝ)+1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (M * A)
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [localize, growth, decay] with n hl hg hd
  rw [hl]
  calc
    _ ≤ ‖y n‖ * ‖D n (x n)‖ := norm_inner_le_norm _ _
    _ ≤ ‖y n‖ * (‖D n‖ * ‖x n‖) :=
      mul_le_mul_of_nonneg_left ((D n).le_opNorm _) (norm_nonneg _)
    _ = ‖y n‖ * ‖x n‖ * ‖D n‖ := by ring
    _ ≤ M * ((n : ℝ)+1)^k * (A / ((n : ℝ)+1)^(k+1)) :=
      mul_le_mul hg hd (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [pow_succ]
      field_simp

end Tests

#print axioms Tests.swap
#print axioms Tests.split
#print axioms Tests.strong
#print axioms Tests.descend
#print axioms Tests.window

end SpectralSeparation

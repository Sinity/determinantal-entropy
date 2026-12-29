-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Prediction.Regression
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! When the kernel is a Gram matrix, the probability of a site given that a finite set is occupied
    is the squared distance of its vector from the span of the vectors of that set. -/
noncomputable section
namespace Prediction
open MeasureTheory Finset
open Matrix hiding row
open scoped ComplexOrder ComplexConjugate InnerProductSpace

variable {V : Type} [DecidableEq V] {μ : Measure (V → Bool)} {K : V → V → ℂ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : V → H}

omit [DecidableEq V] in
lemma given_single (F : Finset V) (x : V → Bool) (i : V) :
    given μ F x {i} = μ.real (cyl F x ∩ {ω | ω i = true}) / μ.real (cyl F x) := by
  simp [given, ones]

/-- One residual vector is orthogonal to every v m, m ∈ E, and its squared length is the
    probability of i given ones on E. -/
theorem Strict.residual (h : Strict μ K) (hv : ∀ i j, K i j = ⟪v i, v j⟫_ℂ) {E : Finset V} {i : V}
    (hi : i ∉ E) : ∃ c : V → ℂ, (∀ m ∈ E, ⟪v m, v i + ∑ m ∈ E, c m • v m⟫_ℂ = 0) ∧
      given μ E (fun _ => true) {i} = ‖v i + ∑ m ∈ E, c m • v m‖ ^ 2 := by
  set A : Matrix E E ℂ := of fun a b => K a.1 b.1 with hA
  have hu : IsUnit A.det := (h.pos E).isUnit.map Matrix.detMonoidHom
  have hcore : core K (Subtype.val : E → V) (fun _ => true) = A := by
    ext a b; simp [core, hA]
  let k : E → ℂ := fun b => K b.1 i
  let d : E → ℂ := A⁻¹ *ᵥ k
  let c : V → ℂ := fun m => if hm : m ∈ E then -d ⟨m, hm⟩ else 0
  have hc : v i + ∑ m ∈ E, c m • v m = v i - ∑ a : E, d a • v a.1 := by
    rw [sub_eq_add_neg, ← sum_neg_distrib, ← sum_coe_sort E]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    simp [c]
  have hd : A *ᵥ d = k := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]
  have orth (m : V) (hm : m ∈ E) : ⟪v m, v i + ∑ m ∈ E, c m • v m⟫_ℂ = 0 := by
    have := congrFun hd ⟨m, hm⟩
    rw [hc, inner_sub_right, inner_sum, sub_eq_zero]
    simp only [inner_smul_right, ← hv]
    rw [show K m i = k ⟨m, hm⟩ from rfl, ← this, mulVec, dotProduct]
    exact sum_congr rfl fun a _ => by simp [hA, mul_comm]
  refine ⟨c, orth, ?_⟩
  have p0 : 0 < μ.real (cyl E fun _ => true) := h.word_pos _ _
  have one := ones_after h.herm h.dpp E (fun _ => true) (u := fun _ : Unit => i)
    (fun _ _ _ => rfl) (fun _ => hi) p0.ne'
  have one : (μ.real (cyl E (fun _ => true) ∩ {ω | ω i = true}) : ℂ) =
      μ.real (cyl E fun _ => true) * after K (Subtype.val : E → V) (fun _ => true) i i := by
    simpa using one
  have len : ((‖v i + ∑ m ∈ E, c m • v m‖ ^ 2 : ℝ) : ℂ) =
      after K (Subtype.val : E → V) (fun _ => true) i i := by
    have sq (r : H) : ((‖r‖ ^ 2 : ℝ) : ℂ) = ⟪r, r⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [sq]
    have : ⟪v i + ∑ m ∈ E, c m • v m, v i + ∑ m ∈ E, c m • v m⟫_ℂ =
        ⟪v i, v i + ∑ m ∈ E, c m • v m⟫_ℂ := by
      have o : ⟪∑ m ∈ E, c m • v m, v i + ∑ m ∈ E, c m • v m⟫_ℂ = 0 := by
        rw [sum_inner]
        exact sum_eq_zero fun m hm => (inner_smul_left _ _ _).trans (by rw [orth m hm, mul_zero])
      exact (inner_add_left _ _ _).trans (by rw [o, add_zero])
    rw [this, hc, inner_sub_right, inner_sum, after, hcore, hv]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [inner_smul_right, ← hv, mul_comm]
    simp only [d, mulVec, dotProduct, mul_sum, k, mul_assoc]
  rw [given_single, div_eq_iff p0.ne']
  apply Complex.ofReal_injective
  rw [one, Complex.ofReal_mul, len, mul_comm]

/-- The probability of i given ones on E is the squared distance from the span over E. -/
theorem Strict.given_le_dist (h : Strict μ K) (hv : ∀ i j, K i j = ⟪v i, v j⟫_ℂ) {E : Finset V}
    {i : V} (hi : i ∉ E) (c : V → ℂ) :
    given μ E (fun _ => true) {i} ≤ ‖v i + ∑ m ∈ E, c m • v m‖ ^ 2 := by
  obtain ⟨d, orth, e⟩ := h.residual hv hi
  set r := v i + ∑ m ∈ E, d m • v m
  have s : v i + ∑ m ∈ E, c m • v m = r + ∑ m ∈ E, (c m - d m) • v m := by
    simp only [r, sub_smul, sum_sub_distrib]; abel
  have o : ⟪r, ∑ m ∈ E, (c m - d m) • v m⟫_ℂ = 0 := by
    rw [inner_sum]
    refine sum_eq_zero fun m hm => ?_
    rw [inner_smul_right, ← inner_conj_symm, orth m hm, map_zero, mul_zero]
  rw [e, s, norm_add_sq (𝕜 := ℂ) r, o]
  simp only [map_zero, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Prediction

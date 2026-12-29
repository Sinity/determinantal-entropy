-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Prediction.Trace

/-! Bounds on large boxes that hold for every set B of sites at once: the squared projections of the
    characters in the box onto 𝓤(B) add up to almost the number of sites of B in the box, and almost all
    these sites have an admissible polynomial with support in B normalized there. -/
noncomputable section
namespace Prediction
open MeasureTheory Filter Topology Finset UnitAddTorus Module
open scoped InnerProductSpace

variable {d : ℕ}

/-- The sites of a box as a type. -/
abbrev Cube (d n : ℕ) := {k : Site d // k ∈ box n}

lemma card_box (n : ℕ) : (#(box n : Finset (Site d)) : ℝ) = (2 * n + 1) ^ d := by
  have : #(box n : Finset (Site d)) = (2 * n + 1) ^ d := by
    rw [box, Fintype.card_piFinset]
    simp only [Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
    congr 1; omega
  rw [this]; push_cast; rfl

/-- Removing a boundary layer of fixed width does not change the size of a large box much. -/
lemma box_ratio (d k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N ≥ N₀, k ≤ N ∧
    (1 - ε) * #(box N : Finset (Site d)) ≤ #(box (N - k) : Finset (Site d)) := by
  have a : Tendsto (fun N : ℕ => (2:ℝ) * N + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have b : Tendsto (fun N : ℕ => (1 - 2 * k / ((2:ℝ) * N + 1)) ^ d) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := (2:ℝ) * k)).div_atTop a)).pow d
    simpa using this
  obtain ⟨N₀, h⟩ := eventually_atTop.mp ((b.eventually_const_lt (show 1 - ε < 1 by linarith)).and
    (eventually_ge_atTop k))
  refine ⟨N₀, fun N hN => ⟨(h N hN).2, ?_⟩⟩
  obtain ⟨l, kN⟩ := h N hN
  have p : (0:ℝ) < 2 * N + 1 := by positivity
  rw [card_box, card_box, Nat.cast_sub kN]
  have e : (2 * ((N:ℝ) - k) + 1) = (1 - 2 * k / ((2:ℝ) * N + 1)) * (2 * N + 1) := by field_simp; ring
  rw [e, mul_pow]
  exact mul_le_mul_of_nonneg_right l.le (pow_nonneg p.le _)

lemma box_pos (n : ℕ) : (0:ℝ) < #(box n : Finset (Site d)) := by rw [card_box]; positivity

lemma box_add {m n : ℕ} {k l : Site d} (hk : k ∈ box m) (hl : l ∈ box n) : k + l ∈ box (m + n) :=
  mem_box.mpr fun i => by
    have := mem_box.mp hk i; have := mem_box.mp hl i
    simp only [Pi.add_apply]; push_cast; omega

namespace Symbol
variable {s : Symbol d}

lemma Is.sum {ι : Type*} (S : Finset ι) {u : ι → L2 d} {c : ι → Site d →₀ ℂ}
    (h : ∀ i ∈ S, s.Is (u i) (c i)) : s.Is (∑ i ∈ S, u i) (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Is.zero
  | insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

section vectors
variable (hr : ∀ᵐ t, 0 < s.f t ∧ s.f t < 1) {c : Site d →₀ ℂ} (hc : c ≠ 0) {w : L2 d} (hw : s.Is w c)

/-- Coefficients of the product of c with the polynomial a on the box. -/
def coef (c : Site d →₀ ℂ) (M : ℕ) : (Cube d M → ℂ) →ₗ[ℂ] (Site d →₀ ℂ) :=
  Fintype.linearCombination ℂ fun k => trans k.1 c

/-- The product of w with the polynomial a on the box. -/
def vect (w : L2 d) (M : ℕ) : (Cube d M → ℂ) →ₗ[ℂ] L2 d :=
  Fintype.linearCombination ℂ fun k => cm (mFourier k.1) w

include hw in
lemma vect_is (M : ℕ) (a : Cube d M → ℂ) : s.Is (vect w M a) (coef c M a) := by
  rw [vect, coef, Fintype.linearCombination_apply, Fintype.linearCombination_apply]
  exact Is.sum _ fun k _ => (hw.trans k.1).smul _

lemma trig_coef (M : ℕ) (a : Cube d M → ℂ) (t : Torus d) :
    trig (coef c M a) t = trig (∑ k, Finsupp.single k.1 (a k)) t * trig c t := by
  rw [coef, Fintype.linearCombination_apply, trig_finset, trig_finset, sum_mul]
  exact sum_congr rfl fun k _ => by rw [trig_smul, trig_trans, trig_single, mul_assoc]

include hc in
lemma coef_inj (M : ℕ) : Function.Injective (coef c M) := by
  classical
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  have z : (∑ k, Finsupp.single k.1 (a k) : Site d →₀ ℂ) = 0 := by
    refine trig_injective ?_
    filter_upwards [trig_ne hc] with t p
    have := trig_coef (c := c) M a t
    rw [ha, trig_zero] at this
    rw [trig_zero]
    exact (mul_eq_zero.mp this.symm).resolve_right p
  funext k
  have := DFunLike.congr_fun z k.1
  simp only [sum_apply, Finsupp.single_apply, Subtype.coe_inj] at this
  simpa using this

include hr in
lemma Is.eq_zero {c : Site d →₀ ℂ} (h : s.Is 0 c) : c = 0 := by
  refine trig_injective ?_
  filter_upwards [h, hr, Lp.coeFn_zero ℂ 2 (volume : Measure (Torus d))] with t p q r
  rw [r] at p
  rw [trig_zero]
  exact (mul_eq_zero.mp p.symm).resolve_left (by exact_mod_cast (wt_pos q).ne')

include hr hc hw in
lemma vect_inj (M : ℕ) : Function.Injective (vect w M) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  have := vect_is hw M a
  rw [ha] at this
  exact (injective_iff_map_eq_zero _).mp (coef_inj hc M) a (this.eq_zero hr)

lemma coef_supp {r M : ℕ} (hs : c.support ⊆ box r) (a : Cube d M → ℂ) {j : Site d}
    (hj : coef c M a j ≠ 0) : j ∈ box (r + M) := by
  rw [coef, Fintype.linearCombination_apply, sum_apply] at hj
  obtain ⟨k, -, h⟩ := exists_ne_zero_of_sum_ne_zero hj
  have h : trans k.1 c j ≠ 0 := fun q => h (by rw [smul_apply, q, smul_zero])
  have := box_add (hs (Finsupp.mem_support_iff.mpr (trans_ne h))) k.2
  rwa [sub_add_cancel] at this

include hc hw in
/-- Almost all sites of B have a normalized admissible polynomial with support in B. -/
theorem unusable_card {r : ℕ} (hs : c.support ⊆ box r) (M : ℕ) (B : Set (Site d))
    (U : Finset (Site d)) (hU : ∀ j ∈ U, j ∈ box (r + M) ∧ j ∈ B ∧ ¬ s.Usable B j) :
    #U + #(box M : Finset (Site d)) ≤ #(box (r + M) : Finset (Site d)) := by
  classical
  let V : Finset (Site d) := box (r + M) \ U
  let C : (Cube d M → ℂ) →ₗ[ℂ] (V → ℂ) :=
    LinearMap.pi fun j => FunLike.evalLinearMap ℂ (Site d →₀ ℂ) j.1 ∘ₗ coef c M
  have inj : Function.Injective C := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    have z (j : Site d) (h : coef c M a j ≠ 0) : j ∈ U := by
      by_contra q
      exact h (congrFun ha ⟨j, mem_sdiff.mpr ⟨coef_supp hs a h, q⟩⟩)
    refine (injective_iff_map_eq_zero _).mp (coef_inj hc M) a (Finsupp.ext fun j => ?_)
    by_contra q
    refine (hU j (z j q)).2.2 ⟨_, _, (vect_is hw M a).smul (coef c M a j)⁻¹, fun k hk => ?_, ?_⟩
    · refine (hU k (z k fun e => hk ?_)).2.1
      rw [smul_apply, e, smul_zero]
    · rw [smul_apply, smul_eq_mul, inv_mul_cancel₀ q]
  have := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi, finrank_pi, Fintype.card_coe, Fintype.card_coe,
    card_sdiff_of_subset fun j hj => (hU j hj).1] at this
  have := card_le_card fun j hj => (hU j hj).1
  omega

include hr hc hw in
/-- The squared projections onto 𝓤(B) on a box. -/
theorem projections {r : ℕ} (hs : c.support ⊆ box r) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ M : ℕ, m ≤ M → ∀ (B : Set (Site d)) (A : Finset (Site d)),
      (∀ j ∈ box (r + M), j ∉ B → j ∈ A) →
      (1 - ε) * #(box (M - m) : Finset (Site d)) - #A ≤
        ∑ j ∈ box (r + M), (1 - Metric.infDist (chr j : L2 d) (s.weighted B : Set (L2 d)) ^ 2) := by
  classical
  obtain ⟨a₀, ha₀⟩ := dense_of_vector hr hc hw (chr 0) (Real.sqrt_pos.mpr hε)
  obtain ⟨m, hm⟩ := exists_box a₀.support
  refine ⟨m, fun M hM B A hA => ?_⟩
  let C : (Cube d M → ℂ) →ₗ[ℂ] (A → ℂ) :=
    LinearMap.pi fun j => FunLike.evalLinearMap ℂ (Site d →₀ ℂ) j.1 ∘ₗ coef c M
  have := count (chr_orth (d := d)) (Q := box (r + M)) (Q' := box (M - m)) (box_mono (by omega))
    (vect w M) (vect_inj hr hc hw M) C (s.weighted B) (fun a ha => ?_) (ε := ε) fun j hj => ?_
  · rwa [Fintype.card_coe] at this
  · refine ⟨_, fun k hk => ?_, vect_is hw M a⟩
    by_contra q
    exact hk (congrFun ha ⟨k, hA k (coef_supp hs a hk) q⟩)
  · refine ⟨fun k => trans j a₀ k.1, ?_⟩
    have sup : (trans j a₀).support ⊆ box M := fun k hk => by
      have := box_add (hm (Finsupp.mem_support_iff.mpr (trans_ne (Finsupp.mem_support_iff.mp hk)))) hj
      rwa [sub_add_cancel, Nat.add_sub_cancel' hM] at this
    have e : vect w M (fun k => trans j a₀ k.1) = cm (mFourier j) (cm (poly a₀) w) := by
      refine eq_of_ae (φ := fun t => trig (trans j a₀) t * w t) ?_ ?_
      · rw [vect, Fintype.linearCombination_apply]
        have h1 : ∀ᵐ t, ∀ k : Cube d M,
            (trans j a₀ k.1 • cm (mFourier k.1) w : L2 d) t = trans j a₀ k.1 * (mFourier k.1 t * w t) := by
          refine ae_all_iff.mpr fun k => ?_
          filter_upwards [Lp.coeFn_smul (trans j a₀ k.1) (cm (mFourier k.1) w), cm_ae (mFourier k.1) w]
            with t p q
          rw [p, Pi.smul_apply, q, smul_eq_mul]
        filter_upwards [h1, Lp.coeFn_finsetSum univ fun k : Cube d M =>
          trans j a₀ k.1 • cm (mFourier k.1) w] with t p q
        rw [q, trig_eq _ sup, sum_mul, ← sum_coe_sort (box M)]
        simp only [Finset.sum_apply]
        exact sum_congr rfl fun k _ => by rw [p k, mul_assoc]
      · filter_upwards [cm_ae (mFourier j) (cm (poly a₀) w), cm_ae (poly a₀) w] with t p q
        rw [p, q, trig_trans, mul_assoc]; rfl
    have e0 : chr j = cm (mFourier j) (chr 0) := by rw [cm_chr, zero_add]
    rw [e, e0, cm_dist]
    have := pow_le_pow_left₀ (norm_nonneg _) ha₀.le 2
    rwa [Real.sq_sqrt hε.le] at this

end vectors

/-- **Uniform box bounds.** -/
theorem box_bounds (hr : ∀ᵐ t, 0 < s.f t ∧ s.f t < 1) (hp : Plus s) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ B : Set (Site d),
      (∀ A : Finset (Site d), (∀ j ∈ box N, j ∉ B → j ∈ A) →
        (1 - ε) * #(box N : Finset (Site d)) - #A ≤
          ∑ j ∈ box N, (1 - Metric.infDist (chr j : L2 d) (s.weighted B : Set (L2 d)) ^ 2)) ∧
      ∀ U : Finset (Site d), (∀ j ∈ U, j ∈ box N ∧ j ∈ B ∧ ¬ s.Usable B j) →
        (#U : ℝ) ≤ ε * #(box N : Finset (Site d)) := by
  obtain ⟨c, hc, w, hw⟩ := hp.vector
  obtain ⟨r, hs⟩ := exists_box c.support
  let δ := min (ε / 2) (1 / 2)
  have δ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have δ1 : δ ≤ ε / 2 := min_le_left _ _
  have δ2 : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨m, hm⟩ := projections hr hc hw hs δ0
  obtain ⟨N₀, hN⟩ := box_ratio d (r + m) δ0
  refine ⟨N₀, fun N h B => ?_⟩
  obtain ⟨le, ratio⟩ := hN N h
  have p := box_pos (d := d) N
  have e : N = r + (N - r) := by omega
  constructor
  · intro A hA
    have := hm (N - r) (by omega) B A (by rwa [← e])
    rw [← e, Nat.sub_sub] at this
    refine le_trans (sub_le_sub_right ?_ _) this
    have := mul_le_mul_of_nonneg_left ratio (by linarith : 0 ≤ 1 - δ)
    refine le_trans ?_ this
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ p.le
    nlinarith [sq_nonneg δ]
  · intro U hU
    have := unusable_card hc hw hs (N - r) B U (by rwa [← e])
    rw [← e] at this
    have q : (#U : ℝ) + #(box (N - r) : Finset (Site d)) ≤ #(box N : Finset (Site d)) := by exact_mod_cast this
    have mono : (#(box (N - (r + m)) : Finset (Site d)) : ℝ) ≤ #(box (N - r) : Finset (Site d)) := by
      exact_mod_cast card_le_card (box_mono (by omega))
    nlinarith

end Symbol
end Prediction

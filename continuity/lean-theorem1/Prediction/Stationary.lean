-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Prediction.Box

/-! Lemma 10 of the paper for the partition into the zeros and the ones of the process. Under the
    integrability condition, almost surely the weighted spaces of the two parts are together dense in
    L², and every site has an admissible polynomial in its own part. -/
noncomputable section
namespace Prediction
open MeasureTheory Filter Topology Finset UnitAddTorus
open scoped InnerProductSpace

variable {d : ℕ}

/-- The set of zeros of a configuration. The set of ones is `zeros (swap ω)`. -/
def zeros (ω : Site d → Bool) : Set (Site d) := {k | ω k = false}

lemma mem_zeros {ω : Site d → Bool} {k : Site d} : k ∈ zeros ω ↔ ω k = false := Iff.rfl

lemma mem_ones {ω : Site d → Bool} {k : Site d} : k ∈ zeros (swap ω) ↔ ω k = true := by
  simp [zeros, swap]

lemma zeros_disj (ω : Site d → Bool) : Disjoint (zeros (swap ω)) (zeros ω) :=
  Set.disjoint_left.mpr fun k h h' => by
    rw [mem_ones] at h; rw [mem_zeros, h] at h'; exact Bool.noConfusion h'

/-- A finite set of zeros persists nearby. -/
lemma zeros_open {ω : Site d → Bool} {F : Finset (Site d)} (h : ∀ k ∈ F, k ∈ zeros ω) :
    ∀ᶠ η in 𝓝 ω, ∀ k ∈ F, k ∈ zeros η := by
  refine (eventually_all_finset F).mpr fun k hk => ?_
  have := (continuous_apply k).tendsto ω ((isOpen_discrete {ω k}).mem_nhds rfl)
  filter_upwards [this] with η hη
  exact (show η k = ω k from hη).trans (h k hk)

/-! ### Two orthogonal subspaces -/

section hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Distances to two orthogonal subspaces. -/
lemma two_proj {K K' : Submodule ℂ H} (o : ∀ u ∈ K, ∀ v ∈ K', ⟪u, v⟫_ℂ = 0) (x : H) :
    ∃ y ∈ K.topologicalClosure, ∃ y' ∈ K'.topologicalClosure,
      ‖x - (y + y')‖ ^ 2 = Metric.infDist x K ^ 2 + Metric.infDist x K' ^ 2 - ‖x‖ ^ 2 := by
  let U := K.topologicalClosure
  let V := K'.topologicalClosure
  have cU : CompleteSpace U := K.isClosed_topologicalClosure.completeSpace_coe
  have cV : CompleteSpace V := K'.isClosed_topologicalClosure.completeSpace_coe
  have o1 : K ≤ K'ᗮ := fun u hu v hv => by rw [← inner_conj_symm, o u hu v hv, map_zero]
  have o2 : U ≤ K'ᗮ := K.topologicalClosure_minimal o1 K'.isClosed_orthogonal
  have o3 : V ≤ Uᗮ := K'.topologicalClosure_minimal
    (fun v hv u hu => by rw [← inner_conj_symm, (o2 hu) v hv, map_zero]) U.isClosed_orthogonal
  have mu := U.starProjection_apply_mem x
  have mv := V.starProjection_apply_mem x
  refine ⟨U.starProjection x, mu, V.starProjection x, mv, ?_⟩
  have a := proj_infDist U x
  have b := proj_infDist V x
  rw [show (U : Set H) = closure K from K.topologicalClosure_coe, Metric.infDist_closure] at a
  rw [show (V : Set H) = closure K' from K'.topologicalClosure_coe, Metric.infDist_closure] at b
  have e : (V.starProjection x : H) = V.starProjection (x - U.starProjection x) := by
    have : V.starProjection (U.starProjection x) = 0 := by
      refine Submodule.eq_starProjection_of_mem_orthogonal V.zero_mem ?_
      rw [sub_zero]
      exact fun v hv => by rw [← inner_conj_symm, (o3 hv) _ mu, map_zero]
    rw [map_sub, this, sub_zero]
  have p1 := Submodule.norm_sq_eq_add_norm_sq_starProjection x U
  have p2 := Submodule.norm_sq_eq_add_norm_sq_starProjection (x - U.starProjection x) V
  rw [U.starProjection_orthogonal_val] at p1
  rw [V.starProjection_orthogonal_val, ← e, sub_sub] at p2
  linarith

end hilbert

namespace Symbol
variable {s : Symbol d}

/-! ### Measurability and translation -/

/-- The squared distance of e_j from the space 𝓤 of the zeros of ω. -/
def defect (s : Symbol d) (j : Site d) (ω : Site d → Bool) : ℝ :=
  Metric.infDist (chr j : L2 d) (s.weighted (zeros ω) : Set (L2 d)) ^ 2

lemma defect_meas (j : Site d) : Measurable (s.defect j) := by
  have : UpperSemicontinuous fun ω => Metric.infDist (chr j : L2 d) (s.weighted (zeros ω) : Set (L2 d)) := by
    intro ω y hy
    obtain ⟨v, ⟨c, hc, hv⟩, lt⟩ := (Metric.infDist_lt_iff (s.weighted (zeros ω)).nonempty).mp hy
    filter_upwards [zeros_open (F := c.support) fun k hk => hc k (Finsupp.mem_support_iff.mp hk)] with η h
    have m : v ∈ s.weighted (zeros η) := ⟨c, fun k hk => h k (Finsupp.mem_support_iff.mpr hk), hv⟩
    exact (Metric.infDist_le_dist_of_mem m).trans_lt lt
  exact this.measurable.pow_const 2

lemma weighted_trans {B B' : Set (Site d)} {a : Site d} (h : ∀ k ∈ B, k + a ∈ B') {v : L2 d}
    (hv : v ∈ s.weighted B) : cm (mFourier a) v ∈ s.weighted B' := by
  obtain ⟨c, hc, hv⟩ := hv
  refine ⟨Symbol.trans a c, fun k hk => ?_, hv.trans a⟩
  have := h _ (hc _ (trans_ne hk))
  rwa [sub_add_cancel] at this

lemma infDist_trans {B B' : Set (Site d)} {a : Site d} (h : ∀ k ∈ B, k + a ∈ B') (j : Site d) :
    Metric.infDist (chr (j + a) : L2 d) (s.weighted B' : Set (L2 d)) ≤
      Metric.infDist (chr j : L2 d) (s.weighted B : Set (L2 d)) := by
  refine (Metric.le_infDist (s.weighted B).nonempty).mpr fun v hv => ?_
  refine (Metric.infDist_le_dist_of_mem (weighted_trans h hv)).trans (le_of_eq ?_)
  rw [← cm_chr, dist_eq_norm, cm_dist, dist_eq_norm]

lemma defect_shift (j a : Site d) (ω : Site d → Bool) : s.defect j (shift a ω) = s.defect (j + a) ω := by
  unfold defect
  congr 1
  refine le_antisymm ?_ (infDist_trans (fun k hk => hk) j)
  have := infDist_trans (s := s) (B := zeros ω) (B' := zeros (shift a ω)) (a := -a) (fun k hk => by
    change ω (k + -a + a) = false
    rw [neg_add_cancel_right]; exact hk) (j + a)
  rwa [add_neg_cancel_right] at this

lemma defect_le (j : Site d) (ω : Site d → Bool) : s.defect j ω ≤ 1 := by
  have : Metric.infDist (chr j : L2 d) (s.weighted (zeros ω) : Set (L2 d)) ≤ 1 := by
    refine (Metric.infDist_le_dist_of_mem (Submodule.zero_mem _)).trans (le_of_eq ?_)
    rw [dist_zero_right]; exact chr_orth.1 j
  exact pow_le_one₀ Metric.infDist_nonneg this

lemma defect_nonneg (j : Site d) (ω : Site d → Bool) : 0 ≤ s.defect j ω := sq_nonneg _

lemma usable_open (j : Site d) : IsOpen {ω | s.Usable (zeros ω) j} := by
  refine isOpen_iff_mem_nhds.mpr fun ω ⟨w, c, hw, hc, cj⟩ => ?_
  filter_upwards [zeros_open (F := c.support) fun k hk => hc k (Finsupp.mem_support_iff.mp hk)] with η h
  exact ⟨w, c, hw, fun k hk => h k (Finsupp.mem_support_iff.mpr hk), cj⟩

lemma Usable.trans {B B' : Set (Site d)} {a : Site d} (h : ∀ k ∈ B, k + a ∈ B') {j : Site d}
    (u : s.Usable B j) : s.Usable B' (j + a) := by
  obtain ⟨w, c, hw, hc, cj⟩ := u
  refine ⟨_, _, hw.trans a, fun k hk => ?_, by rw [trans_apply, cj]⟩
  have := h _ (hc _ (trans_ne hk))
  rwa [sub_add_cancel] at this

lemma usable_shift (j a : Site d) (ω : Site d → Bool) :
    s.Usable (zeros (shift a ω)) j ↔ s.Usable (zeros ω) (j + a) := by
  refine ⟨fun u => u.trans fun k hk => hk, fun u => ?_⟩
  have := u.trans (B' := zeros (shift a ω)) (a := -a) fun k hk => by
    change ω (k + -a + a) = false
    rw [neg_add_cancel_right]; exact hk
  rwa [add_neg_cancel_right] at this

/-- The site j is a zero of ω without admissible polynomial in the zeros. -/
def lack (s : Symbol d) (j : Site d) : Set (Site d → Bool) := {ω | ω j = false ∧ ¬ s.Usable (zeros ω) j}

lemma lack_meas (j : Site d) : MeasurableSet (s.lack j) :=
  (meas_site j false).inter (usable_open j).measurableSet.compl

end Symbol

/-! ### Stationary fields -/

/-- A stationary nonnegative field with small averages over large boxes vanishes almost surely. This is
    `vanishing` in `AlmostEndpoints.lean` for bounded functions of a stationary process. -/
theorem stationary_zero {μ : Measure (Site d → Bool)} [IsProbabilityMeasure μ]
    (st : ∀ a, μ.map (shift a) = μ) (F : Site d → (Site d → Bool) → ℝ) (meas : ∀ j, Measurable (F j))
    (nn : ∀ j ω, 0 ≤ F j ω) {C : ℝ} (bd : ∀ j ω, F j ω ≤ C) (sh : ∀ j a ω, F j (shift a ω) = F (j + a) ω)
    (small : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ ω, ∑ j ∈ box N, F j ω ≤ ε * #(box N : Finset (Site d))) :
    ∀ᵐ ω ∂μ, ∀ j, F j ω = 0 := by
  have int (j : Site d) : Integrable (F j) μ :=
    Integrable.of_bound (meas j).aestronglyMeasurable C (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (nn j ω)]; exact bd j ω)
  have same (j : Site d) : ∫ ω, F j ω ∂μ = ∫ ω, F 0 ω ∂μ := by
    nth_rewrite 2 [← st j]
    rw [integral_map (meas_shift j).aemeasurable (meas 0).aestronglyMeasurable]
    simp only [sh, zero_add]
  have z : ∫ ω, F 0 ω ∂μ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (integral_nonneg (nn 0))
    obtain ⟨N, hN⟩ := small ε hε
    have := integral_mono (integrable_finsetSum (box N) fun j _ => int j) (integrable_const _) hN
    rw [integral_finsetSum _ fun j _ => int j] at this
    simp only [same, sum_const, nsmul_eq_mul, integral_const, probReal_univ, one_smul] at this
    rw [zero_add]
    rw [mul_comm] at this
    exact le_of_mul_le_mul_right this (box_pos N)
  refine ae_all_iff.mpr fun j => ?_
  exact (integral_eq_zero_iff_of_nonneg (nn j) (int j)).mp ((same j).trans z)

/-! ### The conclusion -/

/-- The conclusion of the lemma for one configuration. -/
structure Good (s : Symbol d) (ω : Site d → Bool) : Prop where
  zero : ∀ j, ω j = false → s.Usable (zeros ω) j
  one : ∀ j, ω j = true → s.dual.Usable (zeros (swap ω)) j
  fill : ∀ z : L2 d, (∀ u ∈ s.weighted (zeros ω), ⟪u, z⟫_ℂ = 0) →
    (∀ v ∈ s.dual.weighted (zeros (swap ω)), ⟪v, z⟫_ℂ = 0) → z = 0

lemma shift_swap (a : Site d) (ω : Site d → Bool) : swap (shift a ω) = shift a (swap ω) := rfl

lemma chr_total {z : L2 d} (h : ∀ j, ⟪chr j, z⟫_ℂ = 0) : z = 0 := by
  refine (mFourierBasis (d := Fin d)).repr.map_eq_zero_iff.mp ?_
  ext j
  rw [HilbertBasis.repr_apply_apply, coe_mFourierBasis]
  exact h j

/-- For almost every configuration no zero lacks its polynomial. -/
lemma ae_usable {s : Symbol d} {μ : Measure (Site d → Bool)} [IsProbabilityMeasure μ]
    (st : ∀ a, μ.map (shift a) = μ) (hr : ∀ᵐ t, 0 < s.f t ∧ s.f t < 1) (hp : Plus s) :
    ∀ᵐ ω ∂μ, ∀ j, ω j = false → s.Usable (zeros ω) j := by
  classical
  have := stationary_zero st (fun j ω => (s.lack j).indicator 1 ω)
    (fun j => measurable_one.indicator (Symbol.lack_meas j))
    (fun j ω => Set.indicator_nonneg (fun _ _ => zero_le_one) _) (C := 1)
    (fun j ω => Set.indicator_le_self' (fun _ _ => zero_le_one) ω)
    (fun j a ω => by
      have : shift a ω ∈ s.lack j ↔ ω ∈ s.lack (j + a) :=
        and_congr Iff.rfl (not_congr (Symbol.usable_shift j a ω))
      by_cases q : ω ∈ s.lack (j + a)
      · simp [q, this.mpr q]
      · simp [q, mt this.mp q])
    fun ε hε => by
      obtain ⟨N, hN⟩ := Symbol.box_bounds hr hp hε
      refine ⟨N, fun ω => ?_⟩
      have := (hN N le_rfl (zeros ω)).2 ((box N).filter fun j => ω ∈ s.lack j) fun j hj => by
        obtain ⟨a, b⟩ := mem_filter.mp hj
        exact ⟨a, b.1, b.2⟩
      refine le_trans (le_of_eq ?_) this
      rw [card_filter]
      push_cast
      exact sum_congr rfl fun j _ => by simp [Set.indicator_apply]
  filter_upwards [this] with ω h j hj
  by_contra q
  have := h j
  rw [Set.indicator_of_mem (show ω ∈ s.lack j from ⟨hj, q⟩)] at this
  exact one_ne_zero this

lemma ae_fill {s : Symbol d} {μ : Measure (Site d → Bool)} [IsProbabilityMeasure μ]
    (st : ∀ a, μ.map (shift a) = μ) (hr : ∀ᵐ t, 0 < s.f t ∧ s.f t < 1) (hp : Plus s) (hp' : Plus s.dual) :
    ∀ᵐ ω ∂μ, ∀ z : L2 d, (∀ u ∈ s.weighted (zeros ω), ⟪u, z⟫_ℂ = 0) →
      (∀ v ∈ s.dual.weighted (zeros (swap ω)), ⟪v, z⟫_ℂ = 0) → z = 0 := by
  classical
  have hr' : ∀ᵐ t, 0 < s.dual.f t ∧ s.dual.f t < 1 := by
    filter_upwards [hr] with t p
    rw [Symbol.dual_f]
    constructor <;> linarith [p.1, p.2]
  have two (ω : Site d → Bool) (j : Site d) := two_proj (K := s.weighted (zeros ω))
    (K' := s.dual.weighted (zeros (swap ω)))
    (fun u hu v hv => Symbol.weighted_orth hr (zeros_disj ω) hu hv) (chr j)
  have := stationary_zero st (fun j ω => s.defect j ω + s.dual.defect j (swap ω) - 1)
    (fun j => ((Symbol.defect_meas j).add ((Symbol.defect_meas j).comp meas_swap)).sub_const 1)
    (fun j ω => by
      obtain ⟨y, -, y', -, e⟩ := two ω j
      rw [show ‖(chr j : L2 d)‖ = 1 from chr_orth.1 j, one_pow] at e
      unfold Symbol.defect
      rw [← e]; exact sq_nonneg _) (C := 1)
    (fun j ω => by
      have a := Symbol.defect_le (s := s) j ω
      have b := Symbol.defect_le (s := s.dual) j (swap ω)
      linarith)
    (fun j a ω => by simp only [shift_swap, Symbol.defect_shift])
    fun ε hε => by
      obtain ⟨N₁, h₁⟩ := Symbol.box_bounds hr hp (half_pos hε)
      obtain ⟨N₂, h₂⟩ := Symbol.box_bounds hr' hp' (half_pos hε)
      refine ⟨max N₁ N₂, fun ω => ?_⟩
      set N := max N₁ N₂
      have a := (h₁ N (le_max_left _ _) (zeros ω)).1 ((box N).filter fun j => ω j = true)
        fun j hj q => mem_filter.mpr ⟨hj, by simpa [zeros] using q⟩
      have b := (h₂ N (le_max_right _ _) (zeros (swap ω))).1 ((box N).filter fun j => ¬ ω j = true)
        fun j hj q => mem_filter.mpr ⟨hj, by rwa [mem_ones] at q⟩
      have c := card_filter_add_card_filter_not (s := (box N : Finset (Site d))) fun j => ω j = true
      have c : (#((box N).filter fun j => ω j = true) : ℝ) + #((box N).filter fun j => ¬ ω j = true) =
          #(box N : Finset (Site d)) := by exact_mod_cast c
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at a b
      rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      unfold Symbol.defect
      linarith
  filter_upwards [this] with ω h z hu hv
  refine chr_total fun j => ?_
  obtain ⟨y, my, y', my', e⟩ := two ω j
  have e0 := h j
  unfold Symbol.defect at e0
  rw [show ‖(chr j : L2 d)‖ = 1 from chr_orth.1 j, one_pow, e0, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero] at e
  have o (K : Submodule ℂ (L2 d)) (hK : ∀ u ∈ K, ⟪u, z⟫_ℂ = 0) {y : L2 d} (hy : y ∈ K.topologicalClosure) :
      ⟪y, z⟫_ℂ = 0 := by
    have : z ∈ K.topologicalClosureᗮ := by
      rw [Submodule.orthogonal_closure]; exact hK
    exact this y hy
  rw [e, inner_add_left, o _ hu my, o _ hv my', add_zero]

/-- **Stationary partitions**, for the zeros and the ones of the process. -/
theorem ae_good {s : Symbol d} {μ : Measure (Site d → Bool)} (hμ : IsDPP μ s.kernel)
    (h : Integrability s) : ∀ᵐ ω ∂μ, Good s ω := by
  have := hμ.prob
  obtain ⟨hp, hp'⟩ := integrability_iff.mp h
  have hr := hp.range hp'
  have hr' := hp'.range (by rwa [s.dual_dual])
  have a := ae_usable (s.stationary hμ) hr hp
  have b := ae_usable (s := s.dual) (s.dual.stationary (s.swap_dpp hμ)) hr' hp'
  have b := ae_of_ae_map meas_swap.aemeasurable b
  filter_upwards [a, b, ae_fill (s.stationary hμ) hr hp hp'] with ω a b c
  exact ⟨a, fun j hj => b j (by simp [swap, hj]), c⟩

end Prediction

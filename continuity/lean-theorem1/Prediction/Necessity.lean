-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Prediction.Lower
import Prediction.Average

/-! Necessity in the theorem. If ∫ |p|²/f is infinite for every nonzero trigonometric polynomial p, then
    ones observed on large finite sets drive the prediction after every fixed word to zero, and every
    version is at most zero at its continuity points. -/
noncomputable section
namespace Prediction
open MeasureTheory Filter Topology Finset UnitAddTorus
open scoped ComplexConjugate InnerProductSpace ENNReal

variable {d : ℕ}

/-- ∫ |p|²/f is finite for some nonzero trigonometric polynomial p. -/
def Plus (s : Symbol d) : Prop :=
  ∃ c : Site d →₀ ℂ, c ≠ 0 ∧ ∫⁻ t, ENNReal.ofReal (‖trig c t‖ ^ 2) / ENNReal.ofReal (s.f t) < ∞

/-- A square integrable function with Fourier coefficients on a finite set is a polynomial. -/
lemma exists_trig {u : L2 d} {F : Finset (Site d)} (hu : ∀ k ∉ F, ⟪chr k, u⟫_ℂ = 0) :
    ∃ c : Site d →₀ ℂ, u =ᵐ[volume] trig c := by
  classical
  let c : Site d →₀ ℂ := ∑ k ∈ F, Finsupp.single k ⟪chr k, u⟫_ℂ
  have e : u = ∑ k ∈ F, ⟪chr k, u⟫_ℂ • chr k := by
    have b := (mFourierBasis (d := Fin d)).hasSum_repr u
    have b' : HasSum (fun k => ⟪chr k, u⟫_ℂ • chr k) u := by
      refine b.congr_fun fun k => ?_
      rw [HilbertBasis.repr_apply_apply, coe_mFourierBasis]; rfl
    exact b'.unique (hasSum_sum_of_ne_finset_zero fun k hk => by rw [hu k hk, zero_smul])
  refine ⟨c, ?_⟩
  have a : ∀ᵐ t, ∀ k ∈ F, chr k t = mFourier k t :=
    (eventually_all_finset F).mpr fun k _ => chr_ae k
  have b : (↑(∑ k ∈ F, ⟪chr k, u⟫_ℂ • chr k) : Torus d → ℂ) =ᵐ[volume]
      fun t => ∑ k ∈ F, ⟪chr k, u⟫_ℂ * chr k t := by
    have h1 : ∀ᵐ t, ∀ k ∈ F, (⟪chr k, u⟫_ℂ • chr k : L2 d) t = ⟪chr k, u⟫_ℂ * chr k t :=
      (eventually_all_finset F).mpr fun k _ => Lp.coeFn_smul _ _
    filter_upwards [Lp.coeFn_finsetSum F fun k => ⟪chr k, u⟫_ℂ • chr k, h1] with t p q
    rw [p]
    simp only [Finset.sum_apply]
    exact sum_congr rfl q
  rw [← e] at b
  filter_upwards [a, b] with t p q
  rw [q, trig_finset]
  exact sum_congr rfl fun k hk => by rw [trig_single, p k hk]

namespace Symbol
variable {s : Symbol d}

/-- Without an admissible polynomial, finitely many characters lie in the closed span of all others. -/
theorem mem_closure (hs : ¬ Plus s) (F : Finset (Site d)) (i : Site d) :
    s.vec i ∈ (Submodule.span ℂ (s.vec '' {k | k ∉ F})).topologicalClosure := by
  set M := (Submodule.span ℂ (s.vec '' {k | k ∉ F})).topologicalClosure
  have : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set u : L2 d := s.vec i - M.starProjection (s.vec i)
  have hu : u ∈ Mᗮ := M.sub_starProjection_mem_orthogonal _
  have perp (k : Site d) (hk : k ∉ F) : ⟪s.vec k, u⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hu _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, hk, rfl⟩))
  obtain ⟨c, hc⟩ := exists_trig (u := s.root u) (F := F) fun k hk => by rw [← s.root_inner, perp k hk]
  have c0 : c = 0 := by
    by_contra q
    refine hs ⟨c, q, ?_⟩
    calc
      _ ≤ ∫⁻ t, ENNReal.ofReal (‖u t‖ ^ 2) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hc, s.root_ae u] with t a b
        rw [← a, b, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (s.nonneg t), ENNReal.ofReal_mul (s.nonneg t), mul_div_assoc]
        exact ENNReal.mul_div_le
      _ < ∞ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (sq_int u) (.of_forall fun t => sq_nonneg _)]
        exact ENNReal.ofReal_lt_top
  have r0 : s.root u = 0 := by
    refine Lp.ext (hc.trans ?_)
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Torus d))] with t a
    rw [a, c0]; simp
  have vi : ⟪s.vec i, u⟫_ℂ = 0 := by rw [s.root_inner, r0, inner_zero_right]
  have pm : M.starProjection (s.vec i) ∈ M := M.starProjection_apply_mem _
  have uu : ⟪u, u⟫_ℂ = 0 := by
    nth_rewrite 1 [show u = s.vec i - M.starProjection (s.vec i) from rfl]
    rw [inner_sub_left, vi, (Submodule.mem_orthogonal _ _).mp hu _ pm, sub_zero]
  have : s.vec i = M.starProjection (s.vec i) := sub_eq_zero.mp (inner_self_eq_zero.mp uu)
  rw [this]
  exact pm

variable {μ : Measure (Site d → Bool)}

/-- Ones on a large finite set outside F make every site of F vacant with high probability. -/
theorem forced_small (h : Strict μ s.kernel) (hs : ¬ Plus s) (F : Finset (Site d)) {ε : ℝ}
    (hε : 0 < ε) : ∃ E : Finset (Site d), Disjoint E F ∧
      ∀ i ∈ F, given μ E (fun _ => true) {i} < ε := by
  classical
  have near (i : Site d) : ∃ l : Site d →₀ ℂ, (∀ k, l k ≠ 0 → k ∉ F) ∧
      ‖s.vec i - l.sum fun k a => a • s.vec k‖ ^ 2 < ε := by
    obtain ⟨y, hy, lt⟩ := Metric.mem_closure_iff.mp (mem_closure hs F i) (√ε) (Real.sqrt_pos.mpr hε)
    obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp hy
    refine ⟨l, fun k hk => (Finsupp.mem_supported ℂ l).mp hl (Finsupp.mem_support_iff.mpr hk), ?_⟩
    rw [dist_eq_norm] at lt
    have := pow_lt_pow_left₀ lt (norm_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt hε.le] at this
  choose l hl lt using near
  let E := F.biUnion fun i => (l i).support
  have dis : Disjoint E F := by
    rw [disjoint_biUnion_left]
    exact fun i _ => Finset.disjoint_left.mpr fun k hk => hl i k (Finsupp.mem_support_iff.mp hk)
  refine ⟨E, dis, fun i hi => (h.given_le_dist (v := s.vec) s.kernel_inner
    (Finset.disjoint_right.mp dis hi) (-l i)).trans_lt ?_⟩
  convert lt i using 3
  rw [sub_eq_add_neg, Finsupp.sum_of_support_subset (l i)
    (subset_biUnion_of_mem (fun i => (l i).support) hi) (fun k a => a • s.vec k)
    fun k _ => zero_smul ℂ (s.vec k), ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun m _ => by simp

/-- After any fixed word, further ones make the prediction small. -/
theorem word_small (h : Strict μ s.kernel) (hs : ¬ Plus s) (S : Finset (Site d)) (hS : 0 ∉ S)
    (x : Site d → Bool) {ε : ℝ} (hε : 0 < ε) : ∃ E : Finset (Site d), Disjoint S E ∧ 0 ∉ E ∧
      given μ (S ∪ E) (fill E x) {0} < ε := by
  have := h.dpp.prob
  let δ : ℝ := min ε 1 / (4 * (#S + 1))
  have n0 : (0:ℝ) < 4 * (#S + 1) := by positivity
  have δ0 : 0 < δ := div_pos (lt_min hε one_pos) n0
  obtain ⟨E, dis, small⟩ := forced_small h hs (insert 0 S) δ0
  have dS : Disjoint S E := (dis.mono_right (subset_insert _ _)).symm
  have E0 : 0 ∉ E := Finset.disjoint_right.mp dis (mem_insert_self _ _)
  refine ⟨E, dS, E0, ?_⟩
  -- replace the word on S by zeros
  let z : Site d → Bool := fun i => decide (i ∈ E)
  let T : Finset (Site d) := S.filter fun i => x i = true
  have e1 : given μ (S ∪ E) (fill T z) {0} = given μ (S ∪ E) (fill E x) {0} := by
    refine given_congr (fun i hi => ?_) _
    by_cases iE : i ∈ E
    · simp [fill, z, iE]
    · have iS : i ∈ S := (mem_union.mp hi).resolve_right iE
      cases hx : x i <;> simp [fill, T, z, iE, iS, hx]
  have d0 : Disjoint (S ∪ E) {0} := by simp [hS, E0]
  have up : given μ (S ∪ E) (fill E x) {0} ≤ given μ (S ∪ E) z {0} := by
    rw [← e1]
    exact h.flip d0 z ((filter_subset _ _).trans subset_union_left)
  refine up.trans_lt ?_
  have e2 : cyl (S ∪ E) z = cyl E (fun _ => true) ∩ cyl S fun _ => false := by
    rw [union_comm, cyl_union]
    congr 1
    · exact cyl_congr fun i hi => by simp [z, hi]
    · exact cyl_congr fun i hi => by simp [z, Finset.disjoint_left.mp dS hi]
  set A := cyl E fun _ => true
  have pA : 0 < μ.real A := h.word_pos _ _
  have gi (i : Site d) (hi : i ∈ insert 0 S) : μ.real (A ∩ {ω | ω i = true}) ≤ δ * μ.real A := by
    have := (small i hi).le
    rwa [given_single, div_le_iff₀ pA] at this
  have low : μ.real A * (1 - #S * δ) ≤ μ.real (cyl (S ∪ E) z) := by
    have sub : A ⊆ cyl (S ∪ E) z ∪ ⋃ i ∈ S, A ∩ {ω | ω i = true} := by
      intro ω hω
      by_cases q : ∃ i ∈ S, ω i = true
      · obtain ⟨i, hi, e⟩ := q
        exact .inr (Set.mem_iUnion₂.mpr ⟨i, hi, hω, e⟩)
      · left
        rw [e2]
        exact ⟨hω, fun i hi => by simpa using fun e => q ⟨i, hi, e⟩⟩
    have a := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le _ _)
    have b := (measureReal_biUnion_finset_le (μ := μ) S fun i => A ∩ {ω | ω i = true}).trans
      (sum_le_sum fun i hi => gi i (mem_insert_of_mem hi))
    rw [sum_const, nsmul_eq_mul] at b
    linarith
  have num : μ.real (cyl (S ∪ E) z ∩ {ω | ω 0 = true}) ≤ δ * μ.real A := by
    refine le_trans ?_ (gi 0 (mem_insert_self _ _))
    rw [e2]
    exact measureReal_mono (Set.inter_subset_inter_left _ Set.inter_subset_left)
  have δe : δ * (4 * (#S + 1)) = min ε 1 := div_mul_cancel₀ _ n0.ne'
  have m1 : min ε 1 ≤ 1 := min_le_right _ _
  have m2 : min ε 1 ≤ ε := min_le_left _ _
  have half : #S * δ ≤ 1 / 2 := by nlinarith
  have half' : δ ≤ ε / 4 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) #S) δ0.le]
  rw [given_single, div_lt_iff₀ (h.word_pos _ _)]
  have : μ.real A * (1 / 2) ≤ μ.real (cyl (S ∪ E) z) :=
    (mul_le_mul_of_nonneg_left (by linarith) pA.le).trans low
  nlinarith [mul_le_mul_of_nonneg_right half' pA.le, mul_le_mul_of_nonneg_left this hε.le,
    mul_pos hε pA]

/-- Without an admissible polynomial every version is at most zero at its continuity points. -/
theorem le_zero_of_continuousAt (h : Strict μ s.kernel) (hs : ¬ Plus s) {G : Obs d → ℝ}
    (hG : Averages μ G) {y : Obs d} (hy : ContinuousAt G y) : G y ≤ 0 := by
  classical
  have := h.dpp.prob
  by_contra pos
  have pos : 0 < G y := not_le.mp pos
  have ev : ∀ᶠ z in 𝓝 y, G y / 2 < G z := hy.eventually (lt_mem_nhds (half_lt_self pos))
  rw [nhds_pi, Filter.eventually_iff, Filter.mem_pi'] at ev
  obtain ⟨I, t, ht, sub⟩ := ev
  let S : Finset (Site d) := I.map (Function.Embedding.subtype _)
  have hS : 0 ∉ S := by simp [S]
  obtain ⟨E, dis, E0, lt⟩ := word_small h hs S hS (full y) (half_pos pos)
  refine absurd lt (not_lt.mpr ?_)
  have p := h.word_pos (S ∪ E) (fill E (full y))
  rw [given_single, ← hG.2 _ _ (by simp [hS, E0]), le_div_iff₀ p]
  have c := setIntegral_const (μ := μ) (s := cyl (S ∪ E) (fill E (full y))) (G y / 2)
  rw [smul_eq_mul, mul_comm] at c
  rw [← c]
  refine setIntegral_mono_on (integrable_const _).integrableOn hG.1.integrableOn (meas_cyl _ _)
    fun ω hω => (sub (show others ω ∈ Set.pi (↑I) t from fun i hi => ?_)).le
  have iS : i.1 ∈ S := mem_map_of_mem _ hi
  have e : others ω i = y i := by
    have := hω i.1 (mem_union_left _ iS)
    rw [fill, ite_eq_right (Finset.disjoint_left.mp dis iS), full_apply] at this
    exact this
  rw [e]; exact mem_of_mem_nhds (ht i)

/-- A version that is continuous at almost every observation forces an admissible polynomial. -/
theorem plus_of_continuous (h : Strict μ s.kernel) {G : Obs d → ℝ} (hG : Averages μ G)
    (hc : ∀ᵐ y ∂(μ.map others), ContinuousAt G y) : Plus s := by
  have := h.dpp.prob
  by_contra hs
  have a : ∀ᵐ ω ∂μ, G (others ω) ≤ 0 := by
    filter_upwards [ae_of_ae_map others_meas.aemeasurable hc] with ω hω
    exact le_zero_of_continuousAt h hs hG hω
  have b := hG.2 ∅ (fun _ => true) (notMem_empty _)
  have u : cyl ∅ (fun _ : Site d => true) = Set.univ := by ext; simp [cyl]
  rw [u, setIntegral_univ, Set.univ_inter] at b
  have c : ∫ ω, G (others ω) ∂μ ≤ 0 := integral_nonpos_of_ae a
  have p := h.word_pos {0} fun _ => true
  have e : cyl {0} (fun _ : Site d => true) = {ω | ω 0 = true} := by ext; simp [cyl]
  rw [e] at p
  linarith

end Symbol
end Prediction

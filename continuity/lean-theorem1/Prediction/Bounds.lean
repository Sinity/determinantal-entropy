-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Prediction.Stationary

/-! The two extreme predictions given a full observation. `lo s` is the supremum of 1/(1 + ∫ |p|²(1-f)/f)
    over polynomials p with p̂(0) = 1 whose other frequencies are zeros of the observation, and
    1 - `lo s.dual` of the complementary observation is the upper bound. They are semicontinuous, lie on
    the two sides of all late finite predictions, and agree at every good configuration. -/
noncomputable section
namespace Prediction
open MeasureTheory Filter Topology Finset UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

variable {d : ℕ}

/-- The vector w comes from a polynomial normalized at 0 whose other frequencies are zeros of y. -/
def Symbol.Adm (s : Symbol d) (y : Obs d) (w : L2 d) : Prop :=
  ∃ c : Site d →₀ ℂ, s.Is w c ∧ c 0 = 1 ∧ ∀ k : {i : Site d // i ≠ 0}, c k.1 ≠ 0 → y k = false

/-- The lower bound for the prediction at the observation y. -/
def lo (s : Symbol d) (y : Obs d) : ℝ :=
  sSup (insert 0 {r | ∃ w, s.Adm y w ∧ r = 1 / (1 + ‖w‖ ^ 2)})

section basic
variable {s : Symbol d}

lemma ratio_pos (w : L2 d) : 0 < 1 / (1 + ‖w‖ ^ 2) := by positivity

lemma ratio_le (w : L2 d) : 1 / (1 + ‖w‖ ^ 2) ≤ 1 := by
  rw [div_le_one (by positivity)]; linarith [sq_nonneg ‖w‖]

lemma lo_bdd (s : Symbol d) (y : Obs d) :
    BddAbove (insert 0 {r | ∃ w, s.Adm y w ∧ r = 1 / (1 + ‖w‖ ^ 2)}) :=
  ⟨1, by rintro _ (rfl | ⟨w, -, rfl⟩); exacts [zero_le_one, ratio_le w]⟩

lemma le_lo {y : Obs d} {w : L2 d} (h : s.Adm y w) : 1 / (1 + ‖w‖ ^ 2) ≤ lo s y :=
  le_csSup (lo_bdd s y) (.inr ⟨w, h, rfl⟩)

lemma lo_nonneg (y : Obs d) : 0 ≤ lo s y := le_csSup (lo_bdd s y) (.inl rfl)

lemma lo_le {y : Obs d} {b : ℝ} (h0 : 0 ≤ b) (h : ∀ w, s.Adm y w → 1 / (1 + ‖w‖ ^ 2) ≤ b) : lo s y ≤ b :=
  csSup_le (Set.insert_nonempty _ _) (by rintro _ (rfl | ⟨w, hw, rfl⟩); exacts [h0, h w hw])

/-- Admissibility is an open condition on the observation. -/
lemma adm_open {y : Obs d} {w : L2 d} (h : s.Adm y w) : ∀ᶠ z in 𝓝 y, s.Adm z w := by
  obtain ⟨c, hc, c0, hy⟩ := h
  have fin : {k : {i : Site d // i ≠ 0} | c k.1 ≠ 0}.Finite :=
    (c.support.finite_toSet.preimage Subtype.val_injective.injOn).subset fun k hk => by simpa using hk
  have : ∀ᶠ z in 𝓝 y, ∀ k ∈ {k : {i : Site d // i ≠ 0} | c k.1 ≠ 0}, z k = y k :=
    (eventually_all_finite fin).mpr fun k _ =>
      (continuous_apply k).tendsto y ((isOpen_discrete {y k}).mem_nhds rfl)
  filter_upwards [this] with z hz
  exact ⟨c, hc, c0, fun k hk => (hz k hk).trans (hy k hk)⟩

lemma lo_near (y : Obs d) {a : ℝ} (h : a < lo s y) : ∀ᶠ z in 𝓝 y, a < lo s z := by
  obtain ⟨r, hr, lt⟩ := exists_lt_of_lt_csSup (Set.insert_nonempty _ _) h
  rcases hr with rfl | ⟨w, hw, rfl⟩
  · exact .of_forall fun z => lt.trans_le (lo_nonneg z)
  · filter_upwards [adm_open hw] with z hz
    exact lt.trans_le (le_lo hz)

lemma lo_meas : Measurable (lo s) :=
  LowerSemicontinuous.measurable fun y _ h => lo_near y h

lemma adm_meas : MeasurableSet {y | ∃ w, s.Adm y w} :=
  (isOpen_iff_mem_nhds.mpr fun y ⟨w, hw⟩ => by
    filter_upwards [adm_open hw] with z hz
    exact ⟨w, hz⟩ : IsOpen {y | ∃ w, s.Adm y w}).measurableSet

end basic

/-! ### Comparison with finite predictions -/

section finite
variable {s : Symbol d} {μ : Measure (Site d → Bool)}

/-- Every late finite prediction is above each lower bound. -/
lemma pred_ge (h : Strict μ s.kernel) (pos : ∀ᵐ t, 0 < s.f t) {x : Site d → Bool} {w : L2 d}
    (hw : s.Adm (others x) w) : ∀ᶠ n in atTop, 1 / (1 + ‖w‖ ^ 2) ≤ pred μ n x := by
  obtain ⟨c, hc, c0, hy⟩ := hw
  obtain ⟨n₀, hn⟩ := exists_box c.support
  filter_upwards [eventually_ge_atTop n₀] with n q
  refine s.lower_bound h pos c0 hc hole_zero fun k hk k0 => ⟨?_, hy ⟨k, k0⟩ hk⟩
  exact mem_erase.mpr ⟨k0, box_mono q (hn (Finsupp.mem_support_iff.mpr hk))⟩

lemma pred_nonneg (n : ℕ) (x : Site d → Bool) : 0 ≤ pred μ n x := given_nonneg _ _ _

lemma pred_le_one (h : Strict μ s.kernel) (n : ℕ) (x : Site d → Bool) : pred μ n x ≤ 1 :=
  h.given_le_one _ _ _

lemma pred_swap (h : Strict μ s.kernel) (n : ℕ) (x : Site d → Bool) :
    pred (μ.map swap) n (swap x) = 1 - pred μ n x := by
  have m : MeasurableSet {η : Site d → Bool | η 0 = true} := meas_site 0 true
  have := h.dpp.prob
  have p := h.word_pos (hole n) x
  have a : swap ⁻¹' cyl (hole n) (swap x) = cyl (hole n) x := by
    ext η
    refine forall₂_congr fun i _ => ?_
    change (!η i) = (!x i) ↔ η i = x i
    cases η i <;> cases x i <;> simp
  rw [pred, pred, given_single, given_single, map_measureReal_apply meas_swap (meas_cyl _ _),
    map_measureReal_apply meas_swap ((meas_cyl _ _).inter m), Set.preimage_inter, a]
  have e : cyl (hole n) x ∩ swap ⁻¹' {η | η 0 = true} = cyl (hole n) x \ {η | η 0 = true} := by
    ext η; simp [swap]
  have := measureReal_inter_add_sdiff (μ := μ) (s := cyl (hole n) x) m
  rw [e]
  field_simp
  linarith

variable (h : Strict μ s.kernel) (h' : Strict (μ.map swap) s.dual.kernel)
  (hr : ∀ᵐ t, 0 < s.f t ∧ s.f t < 1)
include h h' hr

lemma pred_le {x : Site d → Bool} {w : L2 d} (hw : s.dual.Adm (swap (others x)) w) :
    ∀ᶠ n in atTop, pred μ n x ≤ 1 - 1 / (1 + ‖w‖ ^ 2) := by
  have pos : ∀ᵐ t, 0 < s.dual.f t := by
    filter_upwards [hr] with t p
    exact sub_pos.mpr p.2
  filter_upwards [pred_ge (x := swap x) h' pos hw] with n q
  rw [pred_swap h] at q
  linarith

/-- The limit of the finite predictions lies between the two bounds. -/
lemma lim_between {x : Site d → Bool} {t : ℝ} (ht : Tendsto (fun n => pred μ n x) atTop (𝓝 t)) :
    lo s (others x) ≤ t ∧ t ≤ 1 - lo s.dual (swap (others x)) := by
  constructor
  · exact lo_le (ge_of_tendsto' ht fun n => pred_nonneg n x)
      fun w hw => ge_of_tendsto ht (pred_ge h (hr.mono fun _ p => p.1) hw)
  · have := lo_le (s := s.dual) (y := swap (others x)) (b := 1 - t)
      (sub_nonneg.mpr (le_of_tendsto' ht fun n => pred_le_one h n x))
      fun w hw => by linarith [le_of_tendsto ht (pred_le h h' hr hw)]
    linarith

/-- The lower bound never exceeds the upper bound. -/
lemma lo_le_hi (y : Obs d) : lo s y ≤ 1 - lo s.dual (swap y) := by
  have e : others (full y) = y := others_full y
  have b := lo_le (s := s.dual) (y := swap y) (b := 1 - lo s y) ?_ fun w hw => ?_
  · linarith
  · refine sub_nonneg.mpr (lo_le zero_le_one fun w _ => ratio_le w)
  · suffices lo s y ≤ 1 - 1 / (1 + ‖w‖ ^ 2) by linarith
    have p := pred_le (x := full y) h h' hr (by rwa [e])
    refine lo_le (sub_nonneg.mpr (ratio_le w)) fun v hv => ?_
    obtain ⟨n, a, b⟩ := (p.and (pred_ge (x := full y) h (hr.mono fun _ p => p.1) (by rwa [e]))).exists
    exact b.trans a

/-- The lower bound is continuous wherever the two bounds agree. -/
theorem lo_continuousAt {y : Obs d} (e : lo s y = 1 - lo s.dual (swap y)) : ContinuousAt (lo s) y := by
  refine tendsto_order.mpr ⟨fun a ha => lo_near y ha, fun b hb => ?_⟩
  have lt : 1 - b < lo s.dual (swap y) := by linarith
  filter_upwards [swap_cont.continuousAt.eventually (lo_near (swap y) lt)] with z hz
  linarith [lo_le_hi h h' hr z]

end finite

/-! ### Reciprocal residuals

`reciprocal` and `collapse` are from `AlmostEndpoints.lean` in `continuity/lean` at commit 4694fc02. -/

section residuals
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- If u spans M, v lies in M and ⟪u,v⟫ = 1, then the lengths of u and v are reciprocal. -/
theorem reciprocal {M : Submodule ℂ E} {u v : E} (hu : u ∈ M) (hv : v ∈ M)
    (pair : ⟪u, v⟫_ℂ = 1) (full : ∀ z ∈ M, ⟪u, z⟫_ℂ = 0 → z = 0) : ‖u‖ ^ 2 * ‖v‖ ^ 2 = 1 := by
  have he : ⟪u, u⟫_ℂ • v - u = 0 := by
    apply full _ (M.sub_mem (M.smul_mem _ hv) hu)
    rw [inner_sub_right, inner_smul_right, pair, mul_one, sub_self]
  have rev : ⟪v, u⟫_ℂ = 1 := by rw [← inner_conj_symm, pair, map_one]
  have h := congrArg (fun z => ⟪v, z⟫_ℂ) he
  rw [inner_sub_right, inner_smul_right, rev, inner_zero_right, sub_eq_zero,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_one]
  exact h

theorem collapse {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * b = 1) :
    1 / (1 + a) = 1 - 1 / (1 + b) := by
  have h₁ : 1 + a ≠ 0 := by linarith
  have h₂ : 1 + b ≠ 0 := by linarith
  field_simp
  linarith

end residuals

/-- The zeros of an observation, as sites. -/
def rest (y : Obs d) : Set (Site d) := {k | ∃ h : k ≠ 0, y ⟨k, h⟩ = false}

/-- The residual of an admissible vector bounds `lo` from below. -/
lemma residual_le_lo {s : Symbol d} {y : Obs d} {w p : L2 d} (hw : s.Adm y w)
    (hp : p ∈ (s.weighted (rest y)).topologicalClosure) : 1 / (1 + ‖w - p‖ ^ 2) ≤ lo s y := by
  have near (δ : ℝ) (hδ : 0 < δ) : 1 / (1 + (‖w - p‖ + δ) ^ 2) ≤ lo s y := by
    obtain ⟨k, hk, lt⟩ := Metric.mem_closure_iff.mp hp δ hδ
    obtain ⟨c, hc, c0, hy⟩ := hw
    obtain ⟨e, he, ek⟩ := hk
    have e0 : e 0 = 0 := by_contra fun q => (he 0 q).1 rfl
    have adm : s.Adm y (w - k) := by
      refine ⟨c - e, hc.sub ek, by simp [c0, e0], fun j hj => ?_⟩
      by_contra q
      have a : c j.1 = 0 := by_contra fun r => q (hy j r)
      have b : e j.1 = 0 := by_contra fun r => q (he j.1 r).2
      exact hj (by simp [a, b])
    refine le_trans ?_ (le_lo adm)
    have : ‖w - k‖ ≤ ‖w - p‖ + δ := by
      rw [dist_eq_norm] at lt
      calc _ = ‖(w - p) + (p - k)‖ := by rw [sub_add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    gcongr
  have c : Tendsto (fun δ : ℝ => 1 / (1 + (‖w - p‖ + δ) ^ 2)) (𝓝[>] 0) (𝓝 (1 / (1 + (‖w - p‖ + 0) ^ 2))) := by
    have gen (r : ℝ) : Continuous fun δ : ℝ => 1 / (1 + (r + δ) ^ 2) := by
      have q (δ : ℝ) : 1 + (r + δ) ^ 2 ≠ 0 := by positivity
      fun_prop (disch := exact q _)
    exact (gen ‖w - p‖).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [add_zero] at c
  exact le_of_tendsto c (by filter_upwards [self_mem_nhdsWithin] with δ hδ using near δ hδ)

/-- Restoring the site 0 adds only the direction of w. -/
lemma restore {s : Symbol d} {ω : Site d → Bool} {w z : L2 d} (hw : s.Adm (others ω) w)
    (hz : ∀ a ∈ s.weighted (rest (others ω)), ⟪a, z⟫_ℂ = 0) (wz : ⟪w, z⟫_ℂ = 0) :
    ∀ a ∈ s.weighted (zeros ω), ⟪a, z⟫_ℂ = 0 := by
  rintro a ⟨p, hp, ha⟩
  obtain ⟨c, hc, c0, hy⟩ := hw
  have m : a - p 0 • w ∈ s.weighted (rest (others ω)) := by
    refine ⟨p - p 0 • c, fun k hk => ?_, ha.sub (hc.smul _)⟩
    have k0 : k ≠ 0 := fun q => hk (by subst q; simp [c0])
    refine ⟨k0, ?_⟩
    by_contra q
    have a : p k = 0 := by_contra fun r => q (hp k r)
    have b : c k = 0 := by_contra fun r => q (hy ⟨k, k0⟩ r)
    exact hk (by simp [a, b])
  have := hz _ m
  rwa [inner_sub_left, inner_smul_left, wz, mul_zero, sub_zero] at this

lemma rest_eq {ω : Site d → Bool} (h : ω 0 = true) : rest (others ω) = zeros ω := by
  ext k
  refine ⟨fun ⟨_, a⟩ => a, fun a => ⟨fun q => ?_, a⟩⟩
  rw [mem_zeros, q, h] at a; exact Bool.noConfusion a

/-- **The bounds agree** at every good configuration that has both admissible polynomials. -/
theorem Good.agree {s : Symbol d} (hr : ∀ᵐ t, 0 < s.f t ∧ s.f t < 1) {ω : Site d → Bool} (g : Good s ω)
    {w v : L2 d} (hw : s.Adm (others ω) w) (hv : s.dual.Adm (swap (others ω)) v) :
    1 - lo s.dual (swap (others ω)) ≤ lo s (others ω) := by
  set y := others ω
  have ys : swap y = others (swap ω) := rfl
  let K := s.weighted (rest y)
  let K' := s.dual.weighted (rest (swap y))
  let U := K.topologicalClosure
  let V := K'.topologicalClosure
  have cU : CompleteSpace U := K.isClosed_topologicalClosure.completeSpace_coe
  have cV : CompleteSpace V := K'.isClosed_topologicalClosure.completeSpace_coe
  have dis : Disjoint (rest (swap y)) (rest y) := Set.disjoint_left.mpr fun k ⟨_, a⟩ ⟨_, b⟩ => by
    rw [swap, b] at a; exact Bool.noConfusion a
  -- orthogonality of the original vectors
  have KK' : ∀ a ∈ K, ∀ b ∈ K', ⟪a, b⟫_ℂ = 0 := fun a ha b hb => Symbol.weighted_orth hr dis ha hb
  have wK' : ∀ b ∈ K', ⟪w, b⟫_ℂ = 0 := by
    rintro b ⟨e, he, hb⟩
    obtain ⟨c, hc, c0, hy⟩ := hw
    rw [Symbol.pairing hr hc hb]
    refine sum_eq_zero fun k hk => ?_
    have : e k = 0 := by
      by_contra q
      obtain ⟨k0, a⟩ := he k q
      rw [swap, hy ⟨k, k0⟩ (Finsupp.mem_support_iff.mp hk)] at a
      exact Bool.noConfusion a
    rw [this, mul_zero]
  have vK : ∀ a ∈ K, ⟪a, v⟫_ℂ = 0 := by
    rintro a ⟨c, hc, ha⟩
    obtain ⟨e, he, e0, hy⟩ := hv
    rw [Symbol.pairing hr ha he]
    refine sum_eq_zero fun k hk => ?_
    obtain ⟨k0, a⟩ := hc k (Finsupp.mem_support_iff.mp hk)
    have : e k = 0 := by
      by_contra q
      have := hy ⟨k, k0⟩ q
      rw [swap, a] at this
      exact Bool.noConfusion this
    rw [this, mul_zero]
  have wv : ⟪w, v⟫_ℂ = 1 := by
    obtain ⟨c, hc, c0, hy⟩ := hw
    obtain ⟨e, he, e0, hy'⟩ := hv
    rw [Symbol.pairing hr hc he, sum_eq_single 0]
    · rw [c0, e0, map_one, one_mul]
    · intro k hk k0
      have : e k = 0 := by
        by_contra q
        have a := hy' ⟨k, k0⟩ q
        rw [swap, hy ⟨k, k0⟩ (Finsupp.mem_support_iff.mp hk)] at a
        exact Bool.noConfusion a
      rw [this, mul_zero]
    · intro q; rw [Finsupp.notMem_support_iff.mp q, map_zero, zero_mul]
  -- passage to closures
  have clo (N : Submodule ℂ (L2 d)) {x : L2 d} (hx : ∀ a ∈ N, ⟪a, x⟫_ℂ = 0) :
      ∀ a ∈ N.topologicalClosure, ⟪a, x⟫_ℂ = 0 := by
    have : x ∈ N.topologicalClosureᗮ := by rw [Submodule.orthogonal_closure]; exact hx
    exact this
  have sym {a b : L2 d} (e : ⟪a, b⟫_ℂ = 0) : ⟪b, a⟫_ℂ = 0 := by rw [← inner_conj_symm, e, map_zero]
  let u := w - U.starProjection w
  let v' := v - V.starProjection v
  have pU := U.starProjection_apply_mem w
  have pV := V.starProjection_apply_mem v
  let M : Submodule ℂ (L2 d) := Uᗮ ⊓ Vᗮ
  have uM : u ∈ M := by
    refine ⟨U.sub_starProjection_mem_orthogonal w, clo K' fun b hb => sym ?_⟩
    rw [inner_sub_left, wK' b hb, zero_sub, neg_eq_zero]
    exact clo K (fun a ha => KK' a ha b hb) _ pU
  have vM : v' ∈ M := by
    refine ⟨clo K fun a ha => ?_, V.sub_starProjection_mem_orthogonal v⟩
    rw [inner_sub_right, vK a ha, zero_sub, neg_eq_zero]
    exact sym (clo K' (fun b hb => sym (KK' a ha b hb)) _ pV)
  have uv : ⟪u, v'⟫_ℂ = 1 := by
    have a : ⟪u, V.starProjection v⟫_ℂ = 0 := sym (uM.2 _ pV)
    have b : ⟪U.starProjection w, v⟫_ℂ = 0 := clo K vK _ pU
    rw [show v' = v - V.starProjection v from rfl, inner_sub_right, a, sub_zero,
      show u = w - U.starProjection w from rfl, inner_sub_left, b, sub_zero, wv]
  have zK {z : L2 d} (hz : z ∈ M) : ∀ a ∈ K, ⟪a, z⟫_ℂ = 0 :=
    fun a ha => hz.1 a (K.le_topologicalClosure ha)
  have zK' {z : L2 d} (hz : z ∈ M) : ∀ a ∈ K', ⟪a, z⟫_ℂ = 0 :=
    fun a ha => hz.2 a (K'.le_topologicalClosure ha)
  have recip : ‖u‖ ^ 2 * ‖v'‖ ^ 2 = 1 := by
    cases h0 : ω 0
    · refine reciprocal uM vM uv fun z hz e => g.fill z ?_ ?_
      · refine restore hw (zK hz) ?_
        have : w = u + U.starProjection w := (sub_add_cancel _ _).symm
        rw [this, inner_add_left, e, hz.1 _ pU, add_zero]
      · rw [← rest_eq (ω := swap ω) (by simp [swap, h0])]
        exact zK' hz
    · rw [mul_comm]
      refine reciprocal vM uM (by rw [← inner_conj_symm, uv, map_one]) fun z hz e => g.fill z ?_ ?_
      · rw [← rest_eq h0]
        exact zK hz
      · refine restore (ω := swap ω) hv (zK' hz) ?_
        have : v = v' + V.starProjection v := (sub_add_cancel _ _).symm
        rw [this, inner_add_left, e, hz.2 _ pV, add_zero]
  have a := residual_le_lo hw pU
  have b := residual_le_lo hv pV
  have c := collapse (sq_nonneg ‖u‖) (sq_nonneg ‖v'‖) recip
  change 1 / (1 + ‖u‖ ^ 2) ≤ _ at a
  change 1 / (1 + ‖v'‖ ^ 2) ≤ _ at b
  linarith

end Prediction

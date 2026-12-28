-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Past.Continuous

/-! Block entropies and their rate H = E h(G). The extreme continuations bound H from below, the
    ordinary predictions from above. -/
noncomputable section
namespace Past
open MeasureTheory Filter Topology Finset
open Real (negMulLog binEntropy)

variable {s : Symbol} {μ : Measure (ℤ → Bool)} (h : Strict μ s.kernel)
include h

lemma word_cyl {n : ℕ} (w : Fin n → Bool) : wordProb μ w = μ.real (cyl (recent n) (write w)) := by
  rw [word_recent h, ← read_pre]
  congr 1
  ext ω
  simp [read, funext_iff]

/-- A word of length n + 1 is a recent word of length n followed by the bit at the origin. -/
lemma word_snoc {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    wordProb μ (Fin.snoc w b : Fin (n + 1) → Bool) =
      μ.real (cyl (recent n) (write w) ∩ {ω | ω 0 = b}) := by
  have m : MeasurableSet {ω : ℤ → Bool | ∀ i : Fin (n + 1), ω (i : ℤ) =
      (Fin.snoc w b : Fin (n + 1) → Bool) i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => meas_site _ _
  rw [wordProb, ← s.real_shift h.dpp (-(n:ℤ)) m, ← read_pre]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_singleton_iff,
    Fin.forall_fin_succ', shift, read, funext_iff]
  simp [sub_eq_add_neg]

/-- Chain rule. -/
theorem blockEntropy_succ (n : ℕ) :
    blockEntropy μ (n + 1) = blockEntropy μ n + ∫ ω, binEntropy (pred μ n ω) ∂μ := by
  have := h.dpp.prob
  have term (w : Fin n → Bool) :
      negMulLog (wordProb μ (Fin.snoc w true : Fin (n + 1) → Bool)) +
        negMulLog (wordProb μ (Fin.snoc w false : Fin (n + 1) → Bool)) =
      negMulLog (wordProb μ w) +
        μ.real (cyl (recent n) (write w)) * binEntropy (pred μ n (write w)) := by
    rw [word_snoc h, word_snoc h, word_cyl h]
    set q := μ.real (cyl (recent n) (write w)) with hq
    have q0 : 0 < q := h.word_pos _ _
    have a : μ.real (cyl (recent n) (write w) ∩ {ω | ω 0 = true}) = pred μ n (write w) * q := by
      rw [pred, given_single]; exact (div_mul_cancel₀ _ q0.ne').symm
    have b : μ.real (cyl (recent n) (write w) ∩ {ω | ω 0 = false}) =
        (1 - pred μ n (write w)) * q := by
      have c := measureReal_inter_add_sdiff (μ := μ) (s := cyl (recent n) (write w))
        (meas_site 0 true)
      have e : cyl (recent n) (write w) ∩ {ω | ω 0 = false} =
          cyl (recent n) (write w) \ {ω | ω 0 = true} := by ext; simp
      rw [e]; linarith
    rw [a, b, Real.negMulLog_mul, Real.negMulLog_mul,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring
  rw [blockEntropy, ← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← sum_add_distrib, blockEntropy,
    int_words (n := n) fun x y e => by rw [pred_congr e], ← sum_add_distrib]
  exact sum_congr rfl fun w _ => term w

lemma blockEntropy_sum (n : ℕ) :
    blockEntropy μ n = ∑ j ∈ range n, ∫ ω, binEntropy (pred μ j ω) ∂μ := by
  have := h.dpp.prob
  induction n with
  | zero =>
    rw [blockEntropy, range_zero, sum_empty]
    refine sum_eq_zero fun w _ => ?_
    have : wordProb μ w = 1 := by simp [wordProb]
    rw [this, Real.negMulLog_one]
  | succ n ih => rw [blockEntropy_succ h, ih, sum_range_succ]

omit h in
lemma ent_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ‖binEntropy x‖ ≤ Real.log 2 := by
  rw [Real.norm_of_nonneg (Real.binEntropy_nonneg h0 h1)]; exact Real.binEntropy_le_log_two

omit h in
/-- A concave function on an interval is at least its smaller endpoint value. -/
lemma ent_min {l x u : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1) (h1 : l ≤ x) (h2 : x ≤ u) :
    min (binEntropy l) (binEntropy u) ≤ binEntropy x :=
  Real.strictConcave_binEntropy.concaveOn.min_le_of_mem_Icc ⟨hl, (h1.trans h2).trans hu⟩
    ⟨hl.trans (h1.trans h2), hu⟩ ⟨h1, h2⟩

lemma bound_meas (n : ℕ) : Measurable fun ω =>
    min (binEntropy (lower μ (recent n) ω)) (binEntropy (upper μ (recent n) ω)) :=
  (Real.binEntropy_continuous.measurable.comp (lower_meas h n)).min
    (Real.binEntropy_continuous.measurable.comp (upper_meas h n))

lemma bound_norm (n : ℕ) (ω : ℤ → Bool) :
    ‖min (binEntropy (lower μ (recent n) ω)) (binEntropy (upper μ (recent n) ω))‖ ≤ Real.log 2 := by
  have l0 := lower_nonneg h n ω
  have u1 := upper_le_one h n ω
  have lu := lower_le_upper h n n ω
  have a := Real.binEntropy_nonneg l0 (lu.trans u1)
  have b := Real.binEntropy_nonneg (l0.trans lu) u1
  rw [Real.norm_of_nonneg (le_min a b)]
  exact (min_le_left _ _).trans Real.binEntropy_le_log_two

lemma upperBound_eq (n : ℕ) : upperBound μ n = ∫ ω, binEntropy (pred μ n ω) ∂μ := by
  have e : far n 0 = ∅ := by simp [far]
  have (ω : ℤ → Bool) : forced μ (recent n) ∅ true ω = pred μ n ω := by
    rw [← low_zero, low_forced h, e]
  simp only [upperBound, this]

section version
variable {G : (Set.Iio (0:ℤ) → Bool) → ℝ}
  (hG : (fun ω => G (past ω)) =ᵐ[μ] μ[bit | MeasurableSpace.comap past inferInstance])
include hG

lemma ent_int : Integrable (fun ω => binEntropy (G (past ω))) μ := by
  have := h.dpp.prob
  refine Integrable.of_bound (Real.binEntropy_continuous.comp_aestronglyMeasurable
    (averages_of_version hG).1.aestronglyMeasurable) (Real.log 2) ?_
  filter_upwards [version_range h hG] with ω a
  exact ent_bound a.1 a.2

/-- The mean entropy of the predictions decreases to that of every version. -/
theorem upperBound_lim :
    Tendsto (upperBound μ) atTop (𝓝 (∫ ω, binEntropy (G (past ω)) ∂μ)) := by
  have := h.dpp.prob
  have l : Tendsto (fun n => ∫ ω, binEntropy (pred μ n ω) ∂μ) atTop
      (𝓝 (∫ ω, binEntropy (G (past ω)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.log 2)
      (fun n => (Real.binEntropy_continuous.measurable.comp (pred_meas μ n)).aestronglyMeasurable)
      (integrable_const _)
      (fun n => .of_forall fun ω => ent_bound (pred_nonneg n ω) (pred_le_one h n ω)) ?_
    filter_upwards [levy h hG] with ω a
    exact (Real.binEntropy_continuous.tendsto _).comp a
  exact l.congr fun n => (upperBound_eq h n).symm

/-- The entropy rate is the mean entropy of the conditional probability given the past. -/
theorem rate : Tendsto (fun n : ℕ => blockEntropy μ n / n) atTop
    (𝓝 (∫ ω, binEntropy (G (past ω)) ∂μ)) := by
  refine (upperBound_lim h hG).cesaro.congr fun n => ?_
  rw [blockEntropy_sum h, div_eq_inv_mul]
  simp only [upperBound_eq h]

/-- Jensen on every recent word. -/
theorem le_upperBound (n : ℕ) : ∫ ω, binEntropy (G (past ω)) ∂μ ≤ upperBound μ n := by
  have := h.dpp.prob
  have av := averages_of_version hG
  have ei := ent_int h hG
  let A (w : Fin n → Bool) : Set (ℤ → Bool) := cyl (recent n) (write w)
  have cover : ⋃ w, A w = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => Set.mem_iUnion.mpr ⟨read n ω, ?_⟩
    exact fun i hi => (write_read n ω i hi).symm
  have disj : Pairwise (Function.onFun Disjoint A) := by
    intro v w q
    simp only [Function.onFun, A, ← read_pre]
    exact Disjoint.preimage _ (Set.disjoint_singleton.mpr q)
  have split := integral_iUnion_fintype (μ := μ) (fun w => meas_cyl _ (write w)) disj
    fun w => ei.integrableOn
  change ∫ ω in ⋃ w, A w, _ ∂μ = _ at split
  rw [cover, setIntegral_univ] at split
  rw [split, upperBound_eq h, int_words (n := n) fun x y e => by rw [pred_congr e]]
  refine sum_le_sum fun w _ => ?_
  have p : 0 < μ.real (A w) := h.word_pos _ _
  have ne : μ (A w) ≠ 0 := fun q => by simp [Measure.real, q] at p
  have j := ConcaveOn.le_map_set_average (μ := μ) (t := A w) (f := fun ω => G (past ω))
    Real.strictConcave_binEntropy.concaveOn Real.binEntropy_continuous.continuousOn isClosed_Icc
    ne (measure_ne_top _ _) (ae_restrict_of_ae (version_range h hG)) av.1.integrableOn
    ei.integrableOn
  rw [setAverage_eq, setAverage_eq, av.2, smul_eq_mul, smul_eq_mul, inv_mul_eq_div, inv_mul_eq_div,
    ← given_single, div_le_iff₀ p, mul_comm] at j
  exact j

/-- Concavity between the two extreme predictions. -/
theorem lowerBound_le (n : ℕ) : lowerBound μ n ≤ ∫ ω, binEntropy (G (past ω)) ∂μ := by
  have := h.dpp.prob
  refine integral_mono_ae (Integrable.of_bound (bound_meas h n).aestronglyMeasurable _
    (.of_forall (bound_norm h n))) (ent_int h hG) ?_
  filter_upwards [version_between h hG] with ω a
  exact ent_min (lower_nonneg h n ω) (upper_le_one h n ω) (a n).1 (a n).2

/-- Every estimate between the two extreme predictions is close to G on average. -/
theorem estimate_le (n : ℕ) {V : (ℤ → Bool) → ℝ}
    (hV : ∀ ω, lower μ (recent n) ω ≤ V ω ∧ V ω ≤ upper μ (recent n) ω) :
    ∫ ω, |G (past ω) - V ω| ∂μ ≤ spread μ n := by
  refine integral_mono_of_nonneg (.of_forall fun ω => abs_nonneg _)
    ((upper_int h n).sub (lower_int h n)) ?_
  filter_upwards [version_between h hG] with ω a
  have v := hV ω
  have g := a n
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end version

omit h in
/-- h is subadditive and symmetric, so |h(y) - h(x)| ≤ h(|y - x|). -/
lemma ent_sub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    |binEntropy y - binEntropy x| ≤ binEntropy (y - x) := by
  have add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
      binEntropy (a + b) ≤ binEntropy a + binEntropy b := by
    rcases (add_nonneg ha hb).eq_or_lt with z | p
    · have a0 : a = 0 := by linarith
      have b0 : b = 0 := by linarith
      simp [a0, b0]
    · have part {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (e : t + u = a + b) :
          t / (a + b) * binEntropy (a + b) ≤ binEntropy t := by
        have := Real.strictConcave_binEntropy.concaveOn.2 ⟨p.le, hab⟩ ⟨le_rfl, zero_le_one⟩
          (div_nonneg ht p.le) (div_nonneg hu p.le) (by rw [← add_div, e, div_self p.ne'])
        simpa [div_mul_cancel₀ _ p.ne'] using this
      have := add_le_add (part ha hb rfl) (part hb ha (add_comm b a))
      rwa [← add_mul, ← add_div, div_self p.ne', one_mul] at this
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have := add hx (sub_nonneg.mpr hxy) (by linarith)
    rw [add_sub_cancel] at this
    linarith
  · have := add (sub_nonneg.mpr hy) (sub_nonneg.mpr hxy) (by linarith)
    rw [show 1 - y + (y - x) = 1 - x by ring, Real.binEntropy_one_sub, Real.binEntropy_one_sub] at this
    linarith

/-- If the mean spread is at most ε, the two entropy bounds differ by at most h(min(ε, 1/2)). -/
theorem gap_le {n : ℕ} {ε : ℝ} (hε : spread μ n ≤ ε) :
    upperBound μ n - lowerBound μ n ≤ binEntropy (min ε (1/2)) := by
  have := h.dpp.prob
  let l := lower μ (recent n)
  let u := upper μ (recent n)
  let p := pred μ n
  have lp (ω : ℤ → Bool) : l ω ≤ p ω := lower_le_pred h n ω
  have pu (ω : ℤ → Bool) : p ω ≤ u ω := pred_le_upper h n ω
  have l0 (ω : ℤ → Bool) : 0 ≤ l ω := lower_nonneg h n ω
  have u1 (ω : ℤ → Bool) : u ω ≤ 1 := upper_le_one h n ω
  -- the distance from the prediction to the endpoint with the smaller entropy
  let d (ω : ℤ → Bool) : ℝ := if binEntropy (l ω) ≤ binEntropy (u ω) then p ω - l ω else u ω - p ω
  have d0 (ω : ℤ → Bool) : 0 ≤ d ω := by
    have := lp ω
    have := pu ω
    dsimp only [d]; split_ifs <;> linarith
  have d1 (ω : ℤ → Bool) : d ω ≤ u ω - l ω := by
    have := lp ω
    have := pu ω
    dsimp only [d]; split_ifs <;> linarith
  have dr (ω : ℤ → Bool) : d ω ∈ Set.Icc (0:ℝ) 1 := ⟨d0 ω, by linarith [d1 ω, l0 ω, u1 ω]⟩
  have dm : Measurable d :=
    Measurable.ite (measurableSet_le
      (Real.binEntropy_continuous.measurable.comp (lower_meas h n))
      (Real.binEntropy_continuous.measurable.comp (upper_meas h n)))
      ((pred_meas μ n).sub (lower_meas h n)) ((upper_meas h n).sub (pred_meas μ n))
  have di : Integrable d μ := .of_bound dm.aestronglyMeasurable 1 (.of_forall fun ω => by
    rw [Real.norm_of_nonneg (d0 ω)]; exact (dr ω).2)
  have ei : Integrable (fun ω => binEntropy (d ω)) μ :=
    .of_bound (Real.binEntropy_continuous.measurable.comp dm).aestronglyMeasurable (Real.log 2)
      (.of_forall fun ω => ent_bound (dr ω).1 (dr ω).2)
  have pi : Integrable (fun ω => binEntropy (p ω)) μ :=
    .of_bound (Real.binEntropy_continuous.measurable.comp (pred_meas μ n)).aestronglyMeasurable
      (Real.log 2) (.of_forall fun ω => ent_bound (pred_nonneg n ω) (pred_le_one h n ω))
  have bi : Integrable (fun ω => min (binEntropy (l ω)) (binEntropy (u ω))) μ :=
    .of_bound (bound_meas h n).aestronglyMeasurable _ (.of_forall (bound_norm h n))
  have point (ω : ℤ → Bool) :
      binEntropy (p ω) - min (binEntropy (l ω)) (binEntropy (u ω)) ≤ binEntropy (d ω) := by
    dsimp only [d]
    split_ifs with q
    · rw [min_eq_left q]
      exact (le_abs_self _).trans (ent_sub (l0 ω) (lp ω) ((pu ω).trans (u1 ω)))
    · rw [min_eq_right (not_le.mp q).le]
      refine (le_abs_self _).trans ?_
      rw [abs_sub_comm]
      exact ent_sub ((l0 ω).trans (lp ω)) (pu ω) (u1 ω)
  have mean : ∫ ω, d ω ∂μ ≤ spread μ n :=
    integral_mono di ((upper_int h n).sub (lower_int h n)) d1
  calc upperBound μ n - lowerBound μ n
      = ∫ ω, (binEntropy (p ω) - min (binEntropy (l ω)) (binEntropy (u ω))) ∂μ := by
        rw [upperBound_eq h, lowerBound, integral_sub pi bi]
    _ ≤ ∫ ω, binEntropy (d ω) ∂μ := integral_mono (pi.sub bi) ei point
    _ ≤ binEntropy (∫ ω, d ω ∂μ) := Real.strictConcave_binEntropy.concaveOn.le_map_integral
        Real.binEntropy_continuous.continuousOn isClosed_Icc (.of_forall dr) di ei
    _ ≤ binEntropy (min ε (1/2)) := by
        have m0 : 0 ≤ ∫ ω, d ω ∂μ := integral_nonneg d0
        rcases le_or_gt (∫ ω, d ω ∂μ) (1/2) with c | c
        · exact Real.binEntropy_strictMonoOn.monotoneOn ⟨m0, by simpa using c⟩
            ⟨le_min (m0.trans (mean.trans hε)) (by norm_num), by simp⟩ (le_min (mean.trans hε) c)
        · rw [min_eq_right (c.le.trans (mean.trans hε)), one_div, Real.binEntropy_two_inv]
          exact Real.binEntropy_le_log_two

/-- If both geometric means are positive, the lower bounds converge to the entropy rate. -/
theorem lowerBound_lim (ha : 0 < GM s.f) (hb : 0 < GM s.dual.f) :
    Tendsto (lowerBound μ) atTop (𝓝 (∫ ω, binEntropy (limit μ (past ω)) ∂μ)) := by
  have := h.dpp.prob
  refine tendsto_integral_of_dominated_convergence (fun _ => Real.log 2)
    (fun n => (bound_meas h n).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall (bound_norm h n)) ?_
  filter_upwards [upper_limit h ha hb] with ω a
  have := ((Real.binEntropy_continuous.tendsto _).comp (lower_limit h ω)).min
    ((Real.binEntropy_continuous.tendsto _).comp a)
  rwa [min_self] at this

end Past

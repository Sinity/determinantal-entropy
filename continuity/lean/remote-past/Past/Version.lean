-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Past.Average
import Mathlib.Probability.Martingale.Convergence

/-! The conditional probability of X₀ = 1 given the whole past is the almost sure limit of the
    predictions from recent words. A zero geometric mean fixes its value at every continuity point
    of every version. This bounds the probability of continuity. -/
noncomputable section
namespace Past
open MeasureTheory Filter Topology Finset
open AddCircle (haarAddCircle)

lemma past_meas : Measurable past := Measurable.of_eval fun i => measurable_pi_apply i.1

/-- A configuration with a given past. -/
def fut (y : Set.Iio (0:ℤ) → Bool) : ℤ → Bool := fun i => if h : i < 0 then y ⟨i, h⟩ else true

lemma fut_past (ω : ℤ → Bool) {i : ℤ} (h : i < 0) : fut (past ω) i = ω i := by simp [fut, past, h]

lemma past_fut (y : Set.Iio (0:ℤ) → Bool) : past (fut y) = y := by
  funext i; simp only [past, fut, show i.1 < 0 from i.2, dite_true]

lemma fut_meas : Measurable fut := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i < 0
  · simpa [fut, h] using measurable_pi_apply (⟨i, h⟩ : Set.Iio (0:ℤ))
  · simp [fut, h]

section words
/-- The word at the n most recent sites, oldest first. -/
def read (n : ℕ) (ω : ℤ → Bool) : Fin n → Bool := fun i => ω ((i:ℤ) - n)

/-- A configuration with a given recent word. -/
def write {n : ℕ} (w : Fin n → Bool) : ℤ → Bool :=
  fun i => if h : (i + n).toNat < n then w ⟨(i + n).toNat, h⟩ else true

lemma read_write {n : ℕ} (w : Fin n → Bool) : read n (write w) = w := by
  funext i
  have : ((i:ℤ) - n + n).toNat = i := by omega
  simp [read, write]

lemma read_eq {n : ℕ} {x y : ℤ → Bool} : read n x = read n y ↔ ∀ i ∈ recent n, x i = y i := by
  constructor
  · intro h i hi
    have hi := mem_recent.mp hi
    have := congrFun h ⟨(i + n).toNat, by omega⟩
    simpa [read, Int.toNat_of_nonneg (show 0 ≤ i + n by omega)] using this
  · intro h
    funext i
    exact h _ (mem_recent.mpr (by have := i.2; omega))

lemma read_pre {n : ℕ} (w : Fin n → Bool) : read n ⁻¹' {w} = cyl (recent n) (write w) := by
  ext ω
  rw [Set.mem_preimage, Set.mem_singleton_iff]
  nth_rewrite 1 [← read_write w]
  exact read_eq

lemma read_meas (n : ℕ) : Measurable (read n) := Measurable.of_eval fun _ => measurable_pi_apply _

/-- Integrals of functions of the recent word are finite sums. -/
lemma int_words {ν : Measure (ℤ → Bool)} [IsFiniteMeasure ν] {n : ℕ} {Φ : (ℤ → Bool) → ℝ}
    (h : ∀ x y : ℤ → Bool, (∀ i ∈ recent n, x i = y i) → Φ x = Φ y) :
    ∫ ω, Φ ω ∂ν = ∑ w : Fin n → Bool, ν.real (cyl (recent n) (write w)) * Φ (write w) := by
  have m : Measurable fun w : Fin n → Bool => Φ (write w) := measurable_of_finite _
  calc
    _ = ∫ ω, Φ (write (read n ω)) ∂ν := integral_congr_ae
      (.of_forall fun ω => h _ _ (read_eq.mp (read_write _).symm))
    _ = ∫ w, Φ (write w) ∂(ν.map (read n)) :=
      (integral_map (read_meas n).aemeasurable m.aestronglyMeasurable).symm
    _ = _ := by
      rw [integral_fintype .of_finite]
      refine sum_congr rfl fun w _ => ?_
      rw [map_measureReal_apply (read_meas n) (measurableSet_singleton w), read_pre, smul_eq_mul]

variable {μ : Measure (ℤ → Bool)} {K : ℤ → ℤ → ℂ} (h : Strict μ K)
include h

/-- The prediction from the recent word averages the bit at the origin. -/
lemma tower {n : ℕ} {Φ : (ℤ → Bool) → ℝ}
    (hΦ : ∀ x y : ℤ → Bool, (∀ i ∈ recent n, x i = y i) → Φ x = Φ y) :
    ∫ ω in {ω | ω 0 = true}, Φ ω ∂μ = ∫ ω, Φ ω * pred μ n ω ∂μ := by
  have := h.dpp.prob
  rw [int_words hΦ, int_words (n := n) fun x y e => by rw [hΦ x y e, pred_congr e]]
  refine sum_congr rfl fun w _ => ?_
  rw [measureReal_restrict_apply (meas_cyl _ _), pred, given_single]
  have := (h.word_pos (recent n) (write w)).ne'
  field_simp

lemma tower_set {n : ℕ} {A : Set (ℤ → Bool)}
    (hA : ∀ x y : ℤ → Bool, (∀ i ∈ recent n, x i = y i) → (x ∈ A ↔ y ∈ A)) :
    ∫ ω in A, pred μ n ω ∂μ = μ.real (A ∩ {ω | ω 0 = true}) := by
  have := h.dpp.prob
  have mA : MeasurableSet A := by
    have : Measurable fun ω => ω ∈ A := meas_local (recent n) fun x y e => propext (hA x y e)
    exact measurableSet_setOfPred.mpr this
  have t := tower h (n := n) (Φ := A.indicator 1) fun x y e => by
    have := hA x y e
    by_cases q : x ∈ A
    · simp [q, this.mp q]
    · simp [q, mt this.mpr q]
  rw [integral_indicator_one mA, measureReal_restrict_apply mA] at t
  rw [t, ← integral_indicator mA]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  by_cases q : ω ∈ A <;> simp [q]

end words

lemma bit_int {μ : Measure (ℤ → Bool)} [IsFiniteMeasure μ] : Integrable bit μ :=
  (integrable_const 1).indicator (meas_site 0 true)

/-! ### Convergence of predictions -/

lemma write_read (n : ℕ) (ω : ℤ → Bool) : ∀ i ∈ recent n, write (read n ω) i = ω i :=
  read_eq.mp (read_write _)

/-- The filtration of recent words. -/
def words : Filtration ℕ (inferInstance : MeasurableSpace (ℤ → Bool)) where
  seq n := MeasurableSpace.comap (read n) inferInstance
  mono' m n q := by
    have e : read m = (fun w => read m (write w)) ∘ read n := by
      funext ω
      refine read_eq.mpr fun i hi => (write_read n ω i ?_).symm
      have := mem_recent.mp hi
      exact mem_recent.mpr ⟨by omega, this.2⟩
    dsimp only
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_finite _).comap_le
  le' n := (read_meas n).comap_le

/-- Recent words generate the whole past. -/
lemma words_sup : ⨆ n, words n = MeasurableSpace.comap past inferInstance := by
  refine le_antisymm (iSup_le fun n => ?_) ?_
  · have e : read n = (fun y => read n (fut y)) ∘ past := by
      funext ω
      exact read_eq.mpr fun i hi => (fut_past ω (recent_neg i hi)).symm
    change MeasurableSpace.comap (read n) inferInstance ≤ _
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono ((read_meas n).comp fut_meas).comap_le
  · refine Measurable.comap_le (@Measurable.of_eval _ _ _ (⨆ n, words n) _ _ fun i => ?_)
    let n := i.1.natAbs
    have i0 : i.1 < 0 := i.2
    have e : (fun ω => past ω i) = (fun w : Fin n → Bool => write w i.1) ∘ read n := by
      funext ω
      exact (write_read n ω i.1 (mem_recent.mpr ⟨by omega, i0⟩)).symm
    rw [e]
    exact ((measurable_of_finite _).comp (comap_measurable (read n))).mono (le_iSup words n) le_rfl

section levy
variable {s : Symbol} {μ : Measure (ℤ → Bool)} (h : Strict μ s.kernel)
  {G : (Set.Iio (0:ℤ) → Bool) → ℝ}
include h

lemma pred_condExp (n : ℕ) : pred μ n =ᵐ[μ] μ[bit | words n] := by
  have := h.dpp.prob
  refine ae_eq_condExp_of_forall_setIntegral_eq (words.le n) bit_int
    (fun A _ _ => (pred_int h n).integrableOn) ?_ ?_
  · rintro _ ⟨B, hB, rfl⟩ -
    rw [tower_set h fun x y e => by simp only [Set.mem_preimage, read_eq.mpr e], bit,
      setIntegral_indicator (meas_site 0 true)]
    simp
  · have e : pred μ n = (fun w => pred μ n (write w)) ∘ read n := by
      funext ω; exact pred_congr fun i hi => (write_read n ω i hi).symm
    rw [e]
    exact ((measurable_of_finite _).comp (comap_measurable (read n))).stronglyMeasurable
      |>.aestronglyMeasurable

/-- Predictions from longer recent words converge to every version almost surely. -/
theorem levy (hG : (fun ω => G (past ω)) =ᵐ[μ] μ[bit | MeasurableSpace.comap past inferInstance]) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => pred μ n ω) atTop (𝓝 (G (past ω))) := by
  have := h.dpp.prob
  have l := tendsto_ae_condExp (μ := μ) (ℱ := words) bit
  rw [words_sup] at l
  filter_upwards [l, hG, ae_all_iff.mpr (pred_condExp h)] with ω a b c
  rw [b]
  exact a.congr fun n => (c n).symm

/-- A version exists for every symbol. -/
theorem exists_version : ∃ G, IsVersion μ G := by
  have := h.dpp.prob
  let G (y : Set.Iio (0:ℤ) → Bool) : ℝ := limsup (fun n => pred μ n (fut y)) atTop
  have e (ω : ℤ → Bool) : G (past ω) = limsup (fun n => pred μ n ω) atTop := by
    refine congrArg (limsup · atTop) (funext fun n => ?_)
    exact pred_congr fun i hi => fut_past ω (recent_neg i hi)
  refine ⟨G, Measurable.limsup fun n => (pred_meas μ n).comp fut_meas, ?_⟩
  have l := tendsto_ae_condExp (μ := μ) (ℱ := words) bit
  rw [words_sup] at l
  filter_upwards [l, ae_all_iff.mpr (pred_condExp h)] with ω a c
  rw [e]
  exact (a.congr fun n => (c n).symm).limsup_eq

/-- Every version lies almost surely between the two extreme predictions after every recent word. -/
lemma version_between
    (hG : (fun ω => G (past ω)) =ᵐ[μ] μ[bit | MeasurableSpace.comap past inferInstance]) :
    ∀ᵐ ω ∂μ, ∀ n, lower μ (recent n) ω ≤ G (past ω) ∧ G (past ω) ≤ upper μ (recent n) ω := by
  filter_upwards [levy h hG] with ω a n
  constructor
  · refine ge_of_tendsto a ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (lower_mono h ω hm).trans (lower_le_pred h m ω)
  · refine le_of_tendsto a ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (pred_le_upper h m ω).trans (upper_anti h ω hm)

lemma version_range
    (hG : (fun ω => G (past ω)) =ᵐ[μ] μ[bit | MeasurableSpace.comap past inferInstance]) :
    ∀ᵐ ω ∂μ, 0 ≤ G (past ω) ∧ G (past ω) ≤ 1 := by
  filter_upwards [version_between h hG] with ω a
  exact ⟨(lower_nonneg h 0 ω).trans (a 0).1, (a 0).2.trans (upper_le_one h 0 ω)⟩

end levy

/-! ### Values at continuity points -/

/-- G has the right average on every recent word. This fixes its values at continuity points. -/
def Averages (μ : Measure (ℤ → Bool)) (G : (Set.Iio (0:ℤ) → Bool) → ℝ) : Prop :=
  Integrable (fun ω => G (past ω)) μ ∧ ∀ (n : ℕ) (x : ℤ → Bool),
    ∫ ω in cyl (recent n) x, G (past ω) ∂μ = μ.real (cyl (recent n) x ∩ {ω | ω 0 = true})

lemma cyl_past (n : ℕ) (x : ℤ → Bool) :
    MeasurableSet[MeasurableSpace.comap past inferInstance] (cyl (recent n) x) := by
  refine ⟨{y | fut y ∈ cyl (recent n) x}, fut_meas (meas_cyl _ _), ?_⟩
  ext ω
  exact forall₂_congr fun i hi => by rw [fut_past ω (recent_neg i hi)]

/-- Versions of the conditional probability average correctly. Measurability is not used. -/
lemma averages_of_version {μ : Measure (ℤ → Bool)} [IsFiniteMeasure μ]
    {G : (Set.Iio (0:ℤ) → Bool) → ℝ}
    (hG : (fun ω => G (past ω)) =ᵐ[μ] μ[bit | MeasurableSpace.comap past inferInstance]) :
    Averages μ G := by
  have hm : MeasurableSpace.comap past inferInstance ≤ (inferInstance : MeasurableSpace (ℤ → Bool)) :=
    past_meas.comap_le
  refine ⟨integrable_condExp.congr hG.symm, fun n x => ?_⟩
  rw [setIntegral_congr_ae ((meas_cyl _ _)) (hG.mono fun ω e _ => e),
    setIntegral_condExp hm bit_int (cyl_past n x), bit, setIntegral_indicator (meas_site 0 true)]
  simp

/-- If GM f = 0, every version is at most 0 at its continuity points. -/
theorem le_zero_of_continuousAt {s : Symbol} {μ : Measure (ℤ → Bool)} (h : Strict μ s.kernel)
    (h0 : GM s.f = 0) {G : (Set.Iio (0:ℤ) → Bool) → ℝ} (hG : Averages μ G)
    {y : Set.Iio (0:ℤ) → Bool} (hy : ContinuousAt G y) : G y ≤ 0 := by
  have := h.dpp.prob
  by_contra pos
  have pos : 0 < G y := not_le.mp pos
  have ev : ∀ᶠ z in 𝓝 y, G y / 2 < G z := hy.eventually (lt_mem_nhds (half_lt_self pos))
  rw [nhds_pi, Filter.eventually_iff, Filter.mem_pi'] at ev
  obtain ⟨I, t, ht, sub⟩ := ev
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i ∈ I, i.1 ∈ recent n := by
    refine ⟨∑ i ∈ I, i.1.natAbs, fun i hi => mem_recent.mpr ⟨?_, i.2⟩⟩
    have a : i.1.natAbs ≤ ∑ i ∈ I, i.1.natAbs :=
      single_le_sum (f := fun m : Set.Iio (0:ℤ) => m.1.natAbs) (fun _ _ => Nat.zero_le _) hi
    omega
  have bound (k : ℕ) : G y / 2 ≤ low μ n k (fut y) := by
    have p := h.word_pos (recent (n + k)) (tail n (fut y))
    rw [low, given_single, ← hG.2, le_div_iff₀ p]
    have c := setIntegral_const (μ := μ) (s := cyl (recent (n + k)) (tail n (fut y))) (G y / 2)
    rw [smul_eq_mul, mul_comm] at c
    rw [← c]
    refine setIntegral_mono_on (integrable_const _).integrableOn hG.1.integrableOn (meas_cyl _ _)
      fun ω hω => (sub (show past ω ∈ Set.pi (↑I) t from fun i hi => ?_)).le
    have r := mem_recent.mp (hn i hi)
    have e : past ω i = y i := by
      have := hω i.1 (mem_recent.mpr ⟨by push_cast; omega, r.2⟩)
      rw [tail, ite_eq_right (by omega)] at this
      rw [past, this, fut, dite_eq_left (show i.1 < 0 from i.2)]
    rw [e]; exact mem_of_mem_nhds (ht i)
  have := ge_of_tendsto' (word_lim h h0 n (fut y)) bound
  linarith

/-- The complementary function is a version for the complementary process. -/
lemma averages_swap {μ : Measure (ℤ → Bool)} [IsFiniteMeasure μ] {G : (Set.Iio (0:ℤ) → Bool) → ℝ}
    (hG : Averages μ G) : Averages (μ.map swap) fun y => 1 - G (swap y) := by
  have ps (ω : ℤ → Bool) : swap (past (swap ω)) = past ω := by funext i; simp [swap, past]
  have eq : (fun ω => 1 - G (swap (past ω))) ∘ swap = fun ω => 1 - G (past ω) := by
    funext ω; simp only [Function.comp_apply, ps]
  let e : (ℤ → Bool) ≃ᵐ (ℤ → Bool) :=
    { toFun := swap, invFun := swap, left_inv := swap_swap, right_inv := swap_swap
      measurable_toFun := meas_swap, measurable_invFun := meas_swap }
  have i1 : Integrable (fun ω => 1 - G (past ω)) μ := (integrable_const 1).sub hG.1
  refine ⟨(integrable_map_equiv e _).mpr (show Integrable (_ ∘ swap) μ by rw [eq]; exact i1), fun n x => ?_⟩
  have pre : swap ⁻¹' cyl (recent n) x = cyl (recent n) (swap x) := by
    ext η
    refine forall₂_congr fun i _ => ?_
    change (!η i) = x i ↔ η i = !x i
    cases η i <;> cases x i <;> simp
  have m1 : MeasurableSet {ω : ℤ → Bool | ω 0 = true} := meas_site 0 true
  rw [map_measureReal_apply meas_swap ((meas_cyl _ _).inter m1), Set.preimage_inter, pre]
  have a : ∫ ω in cyl (recent n) x, (1 - G (swap (past ω))) ∂(μ.map swap) =
      ∫ ω in cyl (recent n) (swap x), (1 - G (past ω)) ∂μ := by
    have := setIntegral_map_equiv (μ := μ) e (fun ω => 1 - G (swap (past ω))) (cyl (recent n) x)
    refine this.trans ?_
    change ∫ ω in swap ⁻¹' cyl (recent n) x, ((fun ω => 1 - G (swap (past ω))) ∘ swap) ω ∂μ = _
    rw [eq, pre]
  have b := integral_sub (μ := μ.restrict (cyl (recent n) (swap x))) (integrable_const (1:ℝ))
    hG.1.integrableOn
  have c : cyl (recent n) (swap x) ∩ swap ⁻¹' {ω | ω 0 = true} =
      cyl (recent n) (swap x) \ {ω | ω 0 = true} := by ext; simp [swap]
  have d := measureReal_inter_add_sdiff (μ := μ) (s := cyl (recent n) (swap x)) m1
  rw [a, b, hG.2, c, setIntegral_const, smul_eq_mul, mul_one]
  linarith

section failure
variable {s : Symbol} {μ : Measure (ℤ → Bool)} (h : Strict μ s.kernel)
  {G : (Set.Iio (0:ℤ) → Bool) → ℝ}
include h

/-- If GM(1 - f) = 0, every version is at least 1 at its continuity points. -/
theorem one_le_of_continuousAt (h0 : GM s.dual.f = 0) (hG : Averages μ G)
    {y : Set.Iio (0:ℤ) → Bool} (hy : ContinuousAt G y) : 1 ≤ G y := by
  have := h.dpp.prob
  have sc : Continuous (swap : (Set.Iio (0:ℤ) → Bool) → _) :=
    continuous_pi fun i => continuous_of_discreteTopology.comp (continuous_apply i)
  have c : ContinuousAt (fun z => 1 - G (swap z)) (swap y) := by
    refine continuousAt_const.sub (ContinuousAt.comp (g := G) ?_ sc.continuousAt)
    rwa [swap_swap]
  have := le_zero_of_continuousAt (Symbol.strict_swap h) h0 (averages_swap hG) c
  rw [swap_swap] at this
  linarith

/-- P(X₀ = 1) = ∫ f. -/
lemma density : μ.real {ω | ω 0 = true} = ∫ t, s.f t ∂haarAddCircle := by
  apply Complex.ofReal_injective
  have := h.dpp.minors {0}
  rw [← integral_complex_ofReal]
  simpa [Symbol.kernel, AddCircle.fourierCoeff, Matrix.det_unique] using this

variable (hG : (fun ω => G (past ω)) =ᵐ[μ] μ[bit | MeasurableSpace.comap past inferInstance])
include hG

lemma version_mean : ∫ ω, G (past ω) ∂μ = ∫ t, s.f t ∂haarAddCircle := by
  have := h.dpp.prob
  have a := (averages_of_version hG).2 0 fun _ => true
  have u : cyl (recent 0) (fun _ => true) = Set.univ := by ext; simp [cyl, recent]
  rw [u, setIntegral_univ, Set.univ_inter] at a
  rw [a, density h]

omit h hG in
/-- A function that is at most 1, and at most 0 on C, has mean at most P(not C). -/
lemma mean_le_compl [IsFiniteMeasure μ] {Φ : (ℤ → Bool) → ℝ} {C : Set (ℤ → Bool)}
    (hC : MeasurableSet C) (hΦ : Integrable Φ μ) (le : ∀ᵐ ω ∂μ, Φ ω ≤ 1)
    (on : ∀ ω ∈ C, Φ ω ≤ 0) : ∫ ω, Φ ω ∂μ ≤ μ.real Cᶜ := by
  rw [← integral_indicator_one hC.compl]
  refine integral_mono_ae hΦ ((integrable_const 1).indicator hC.compl) ?_
  filter_upwards [le] with ω a
  by_cases q : ω ∈ C
  · simpa [q] using on ω q
  · simpa [q] using a

/-- If GM f = 0, every version is discontinuous at the past with probability at least ∫ f. -/
theorem discontinuity_one (h0 : GM s.f = 0) :
    ∫ t, s.f t ∂haarAddCircle ≤ (μ.map past).real {y | ¬ ContinuousAt G y} := by
  have := h.dpp.prob
  have av := averages_of_version hG
  have mC : MeasurableSet {y | ContinuousAt G y} := measurableSet_of_continuousAt G
  rw [← version_mean h hG, ← Set.compl_ofPred, map_measureReal_apply past_meas mC.compl]
  exact mean_le_compl (past_meas mC) av.1 ((version_range h hG).mono fun ω a => a.2)
    fun ω hω => le_zero_of_continuousAt h h0 av hω

/-- If GM(1 - f) = 0, every version is discontinuous at the past with probability at least
    ∫ (1 - f). -/
theorem discontinuity_zero (h0 : GM s.dual.f = 0) :
    ∫ t, (1 - s.f t) ∂haarAddCircle ≤ (μ.map past).real {y | ¬ ContinuousAt G y} := by
  have := h.dpp.prob
  have av := averages_of_version hG
  have mC : MeasurableSet {y | ContinuousAt G y} := measurableSet_of_continuousAt G
  have fi : Integrable s.f (haarAddCircle (T := 1)) := by
    refine Integrable.of_bound s.meas.aestronglyMeasurable 1 (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (s.nonneg t)]; exact s.le_one t
  have e : ∫ t, (1 - s.f t) ∂haarAddCircle = ∫ ω, (1 - G (past ω)) ∂μ := by
    rw [integral_sub (integrable_const _) fi, integral_sub (integrable_const _) av.1,
      version_mean h hG]
    simp
  rw [e, ← Set.compl_ofPred, map_measureReal_apply past_meas mC.compl]
  refine mean_le_compl (past_meas mC) ((integrable_const 1).sub av.1)
    ((version_range h hG).mono fun ω a => ?_) fun ω hω => ?_
  · linarith [a.1]
  · linarith [one_le_of_continuousAt h h0 av hω]

/-- If both geometric means are zero, every version is discontinuous at every past. -/
theorem nowhere_continuous (h0 : GM s.f = 0) (h1 : GM s.dual.f = 0)
    (y : Set.Iio (0:ℤ) → Bool) : ¬ ContinuousAt G y := by
  intro hy
  have := h.dpp.prob
  have av := averages_of_version hG
  linarith [le_zero_of_continuousAt h h0 av hy, one_le_of_continuousAt h h1 av hy]

/-- If one of the geometric means is zero, no version is continuous at almost every past. -/
theorem not_continuous (h0 : GM s.f = 0 ∨ GM s.dual.f = 0) :
    ¬ ∀ᵐ y ∂(μ.map past), ContinuousAt G y := by
  intro hc
  have := h.dpp.prob
  have null : (μ.map past).real {y | ¬ ContinuousAt G y} = 0 := by
    rw [Measure.real, ae_iff.mp hc, ENNReal.toReal_zero]
  have p1 : 0 < ∫ t, s.f t ∂haarAddCircle := by
    rw [← density h]; simpa [cyl] using h.word_pos {0} fun _ => true
  have p0 : 0 < ∫ t, (1 - s.f t) ∂haarAddCircle := by
    have h' := Symbol.strict_swap h
    change 0 < ∫ t, s.dual.f t ∂haarAddCircle
    rw [← density h']; simpa [cyl] using h'.word_pos {0} fun _ => true
  rcases h0 with h0 | h0
  · linarith [discontinuity_one h hG h0]
  · linarith [discontinuity_zero h hG h0]

end failure
end Past

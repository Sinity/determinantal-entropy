-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Prediction.Symbol
import Mathlib.Probability.Martingale.Convergence

/-! Versions of the prediction have the right average on every cylinder. Predictions from growing
    boxes converge to the prediction from all other sites almost surely. The arguments are those of `Past/Version.lean` in
    `continuity/lean/remote-past` at commit 4694fc02, with boxes in place of recent words. -/
noncomputable section
namespace Prediction
open MeasureTheory Filter Topology Finset

variable {d : ℕ}

/-- Observations of all sites other than the origin. -/
abbrev Obs (d : ℕ) := {i : Site d // i ≠ 0} → Bool

lemma others_meas : Measurable (others : (Site d → Bool) → Obs d) :=
  Measurable.of_eval fun i => measurable_pi_apply i.1

/-- A configuration with a given observation. -/
def full (y : Obs d) : Site d → Bool := fun i => if h : i ≠ 0 then y ⟨i, h⟩ else true

lemma full_others (ω : Site d → Bool) {i : Site d} (h : i ≠ 0) : full (others ω) i = ω i := by
  simp [full, others, h]

lemma full_apply (y : Obs d) (i : {i : Site d // i ≠ 0}) : full y i.1 = y i := by
  simp [full, i.2]

lemma others_full (y : Obs d) : others (full y) = y := by
  funext i; exact full_apply y i

lemma full_meas : Measurable (full : Obs d → Site d → Bool) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i ≠ 0
  · simpa [full, h] using measurable_pi_apply (⟨i, h⟩ : {i : Site d // i ≠ 0})
  · simp [full, h]

lemma bit_int {μ : Measure (Site d → Bool)} [IsFiniteMeasure μ] : Integrable bit μ :=
  (integrable_const 1).indicator (meas_site 0 true)

/-- G has the right average on every cylinder. -/
def Averages (μ : Measure (Site d → Bool)) (G : Obs d → ℝ) : Prop :=
  Integrable (fun ω => G (others ω)) μ ∧ ∀ (S : Finset (Site d)) (x : Site d → Bool), 0 ∉ S →
    ∫ ω in cyl S x, G (others ω) ∂μ = μ.real (cyl S x ∩ {ω | ω 0 = true})

lemma cyl_others {S : Finset (Site d)} (hS : 0 ∉ S) (x : Site d → Bool) :
    MeasurableSet[MeasurableSpace.comap others inferInstance] (cyl S x) := by
  refine ⟨{y | full y ∈ cyl S x}, full_meas (meas_cyl _ _), ?_⟩
  ext ω
  exact forall₂_congr fun i hi => by rw [full_others ω fun q : i = 0 => hS (q ▸ hi)]

lemma averages_of_version {μ : Measure (Site d → Bool)} [IsFiniteMeasure μ] {G : Obs d → ℝ}
    (hG : (fun ω => G (others ω)) =ᵐ[μ] μ[bit | MeasurableSpace.comap others inferInstance]) :
    Averages μ G := by
  have hm : MeasurableSpace.comap others inferInstance ≤
      (inferInstance : MeasurableSpace (Site d → Bool)) := others_meas.comap_le
  refine ⟨integrable_condExp.congr hG.symm, fun S x hS => ?_⟩
  rw [setIntegral_congr_ae (meas_cyl _ _) (hG.mono fun ω e _ => e),
    setIntegral_condExp hm bit_int (cyl_others hS x), bit, setIntegral_indicator (meas_site 0 true)]
  simp

/-- The complementary function has the right averages for the complementary process. -/
lemma averages_swap {μ : Measure (Site d → Bool)} [IsFiniteMeasure μ] {G : Obs d → ℝ}
    (hG : Averages μ G) : Averages (μ.map swap) fun y => 1 - G (swap y) := by
  have ps (ω : Site d → Bool) : swap (others (swap ω)) = others ω := by
    funext i; simp [swap, others]
  have eq : (fun ω => 1 - G (swap (others ω))) ∘ swap = fun ω => 1 - G (others ω) := by
    funext ω; simp only [Function.comp_apply, ps]
  let e : (Site d → Bool) ≃ᵐ (Site d → Bool) :=
    { toFun := swap, invFun := swap, left_inv := swap_swap, right_inv := swap_swap
      measurable_toFun := meas_swap, measurable_invFun := meas_swap }
  have i1 : Integrable (fun ω => 1 - G (others ω)) μ := (integrable_const 1).sub hG.1
  refine ⟨(integrable_map_equiv e _).mpr (show Integrable (_ ∘ swap) μ by rw [eq]; exact i1),
    fun S x hS => ?_⟩
  have pre : swap ⁻¹' cyl S x = cyl S (swap x) := by
    ext η
    refine forall₂_congr fun i _ => ?_
    change (!η i) = x i ↔ η i = !x i
    cases η i <;> cases x i <;> simp
  have m1 : MeasurableSet {ω : Site d → Bool | ω 0 = true} := meas_site 0 true
  rw [map_measureReal_apply meas_swap ((meas_cyl _ _).inter m1), Set.preimage_inter, pre]
  have a : ∫ ω in cyl S x, (1 - G (swap (others ω))) ∂(μ.map swap) =
      ∫ ω in cyl S (swap x), (1 - G (others ω)) ∂μ := by
    have := setIntegral_map_equiv (μ := μ) e (fun ω => 1 - G (swap (others ω))) (cyl S x)
    refine this.trans ?_
    change ∫ ω in swap ⁻¹' cyl S x, ((fun ω => 1 - G (swap (others ω))) ∘ swap) ω ∂μ = _
    rw [eq, pre]
  have b := integral_sub (μ := μ.restrict (cyl S (swap x))) (integrable_const (1:ℝ))
    hG.1.integrableOn
  have c : cyl S (swap x) ∩ swap ⁻¹' {ω | ω 0 = true} =
      cyl S (swap x) \ {ω | ω 0 = true} := by ext; simp [swap]
  have d := measureReal_inter_add_sdiff (μ := μ) (s := cyl S (swap x)) m1
  rw [a, b, hG.2 _ _ hS, c, setIntegral_const, smul_eq_mul, mul_one]
  linarith

/-! ### Convergence of predictions along boxes -/

/-- The cube [-n,n]^d. -/
def box (n : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Icc (-(n:ℤ)) n

lemma mem_box {n : ℕ} {k : Site d} : k ∈ box n ↔ ∀ i, -(n:ℤ) ≤ k i ∧ k i ≤ n := by
  simp [box]

lemma box_mono {m n : ℕ} (h : m ≤ n) : (box m : Finset (Site d)) ⊆ box n := fun k hk =>
  mem_box.mpr fun i => by have := mem_box.mp hk i; omega

lemma exists_box (F : Finset (Site d)) : ∃ n : ℕ, F ⊆ box n := by
  refine ⟨∑ k ∈ F, ∑ i, (k i).natAbs, fun k hk => mem_box.mpr fun i => ?_⟩
  have a : (k i).natAbs ≤ ∑ i, (k i).natAbs :=
    single_le_sum (f := fun i => (k i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have b : ∑ i, (k i).natAbs ≤ ∑ k ∈ F, ∑ i, (k i).natAbs :=
    single_le_sum (f := fun k : Site d => ∑ i, (k i).natAbs) (fun _ _ => Nat.zero_le _) hk
  omega

/-- The box without the origin. -/
def hole (n : ℕ) : Finset (Site d) := (box n).erase 0

lemma hole_zero {n : ℕ} : (0 : Site d) ∉ hole n := notMem_erase _ _

lemma hole_mono {m n : ℕ} (h : m ≤ n) : (hole m : Finset (Site d)) ⊆ hole n :=
  erase_subset_erase _ (box_mono h)

/-- The prediction from the observed bits in the box. -/
def pred (μ : Measure (Site d → Bool)) (n : ℕ) (ω : Site d → Bool) : ℝ := given μ (hole n) ω {0}

lemma given_congr {μ : Measure (Site d → Bool)} {F : Finset (Site d)} {x y : Site d → Bool}
    (h : ∀ i ∈ F, x i = y i) (E : Finset (Site d)) : given μ F x E = given μ F y E := by
  unfold given; rw [cyl_congr h]

/-- Words on the box without the origin. -/
abbrev Word (d n : ℕ) := {i : Site d // i ∈ hole n} → Bool

/-- The word on the box. -/
def read (n : ℕ) (ω : Site d → Bool) : Word d n := fun i => ω i

lemma read_meas (n : ℕ) : Measurable (read n : (Site d → Bool) → _) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- A configuration with a given word on the box. -/
def write {n : ℕ} (w : Word d n) : Site d → Bool :=
  fun i => if h : i ∈ hole n then w ⟨i, h⟩ else true

lemma write_read (n : ℕ) (ω : Site d → Bool) : ∀ i ∈ hole n, write (read n ω) i = ω i := by
  intro i hi; simp [write, read, hi]

lemma read_pre {n : ℕ} (w : Word d n) :
    read n ⁻¹' {w} = cyl (hole n) (write w) := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, cyl, Set.mem_ofPred_eq, funext_iff, read, write,
    Subtype.forall]
  exact forall₂_congr fun i hi => by simp [hi]

/-- The filtration of words on boxes. -/
def words : Filtration ℕ (inferInstance : MeasurableSpace (Site d → Bool)) where
  seq n := MeasurableSpace.comap (read n) inferInstance
  mono' m n q := by
    have e : (read m : (Site d → Bool) → _) = (fun w => read m (write w)) ∘ read n := by
      funext ω i
      exact (write_read n ω i.1 (hole_mono q i.2)).symm
    dsimp only
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_finite _).comap_le
  le' n := (read_meas n).comap_le

/-- The words on boxes generate the whole observation. -/
lemma words_sup : ⨆ n, words (d := d) n = MeasurableSpace.comap others inferInstance := by
  refine le_antisymm (iSup_le fun n => ?_) ?_
  · have e : (read n : (Site d → Bool) → _) = (fun y => read n (full y)) ∘ others := by
      funext ω i
      exact (full_others ω fun q => hole_zero (q ▸ i.2)).symm
    change MeasurableSpace.comap (read n) inferInstance ≤ _
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono ((read_meas n).comp full_meas).comap_le
  · refine Measurable.comap_le (@Measurable.of_eval _ _ _ (⨆ n, words n) _ _ fun i => ?_)
    obtain ⟨n, hn⟩ := exists_box {i.1}
    have hi : i.1 ∈ hole n := mem_erase.mpr ⟨i.2, hn (mem_singleton_self _)⟩
    have e : (fun ω : Site d → Bool => others ω i) = (fun w => write w i.1) ∘ read n := by
      funext ω
      exact (write_read n ω i.1 hi).symm
    rw [e]
    exact ((measurable_of_finite _).comp (comap_measurable (read n))).mono (le_iSup words n) le_rfl

section levy
variable {μ : Measure (Site d → Bool)} {K : Site d → Site d → ℂ} (h : Strict μ K)
include h

lemma pred_condExp (n : ℕ) : pred μ n =ᵐ[μ] μ[bit | words n] := by
  have := h.dpp.prob
  have e : pred μ n = (fun w => pred μ n (write w)) ∘ read n := by
    funext ω; exact given_congr (fun i hi => (write_read n ω i hi).symm) _
  have pm : Measurable (pred μ n) := by
    rw [e]; exact (measurable_of_finite _).comp (read_meas n)
  have pi : Integrable (pred μ n) μ := Integrable.of_bound pm.aestronglyMeasurable 1 (.of_forall fun ω => by
    rw [pred, Real.norm_of_nonneg (given_nonneg _ _ _)]; exact h.given_le_one _ _ _)
  refine ae_eq_condExp_of_forall_setIntegral_eq (words.le n) bit_int
    (fun A _ _ => pi.integrableOn) ?_ ?_
  · rintro _ ⟨B, hB, rfl⟩ -
    classical
    have u : (read n ⁻¹' B : Set (Site d → Bool)) = ⋃ w ∈ B.toFinset, read n ⁻¹' {w} := by
      ext ω; simp
    have m (w : Word d n) : MeasurableSet (read n ⁻¹' {w} : Set (Site d → Bool)) :=
      read_meas n (measurableSet_singleton w)
    have dis : (↑B.toFinset : Set (Word d n)).PairwiseDisjoint fun w => (read n ⁻¹' {w} : Set (Site d → Bool)) :=
      fun a _ b _ q => Set.disjoint_left.mpr fun ω h1 h2 => q (h1.symm.trans h2)
    rw [u, integral_biUnion_finset _ (fun w _ => m w) dis fun w _ => pi.integrableOn,
      integral_biUnion_finset _ (fun w _ => m w) dis fun w _ => bit_int.integrableOn]
    refine sum_congr rfl fun w _ => ?_
    have c : ∫ ω in cyl (hole n) (write w), pred μ n ω ∂μ =
        ∫ ω in cyl (hole n) (write w), pred μ n (write w) ∂μ :=
      setIntegral_congr_fun (meas_cyl _ _) fun ω hω => given_congr hω _
    rw [read_pre, c, setIntegral_const, bit, setIntegral_indicator (meas_site 0 true),
      pred, given_single, smul_eq_mul, mul_div_cancel₀ _ (h.word_pos _ _).ne']
    simp
  · rw [e]
    exact ((measurable_of_finite _).comp (comap_measurable (read n))).stronglyMeasurable
      |>.aestronglyMeasurable

/-- Predictions from growing boxes converge to the conditional probability almost surely. -/
theorem levy : ∀ᵐ ω ∂μ, Tendsto (fun n => pred μ n ω) atTop
    (𝓝 ((μ[bit | MeasurableSpace.comap others inferInstance]) ω)) := by
  have := h.dpp.prob
  have l := tendsto_ae_condExp (μ := μ) (ℱ := words) bit
  rw [words_sup] at l
  filter_upwards [l, ae_all_iff.mpr (pred_condExp h)] with ω a c
  exact a.congr fun n => (c n).symm

end levy
end Prediction

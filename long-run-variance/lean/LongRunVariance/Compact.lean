import LongRunVariance.Moments
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
noncomputable section
namespace LongRunVariance

abbrev Path := ℤ → ℝ
abbrev Laws := ProbabilityMeasure Path

def box (B : ℝ) : Set Path :=
  Set.univ.pi fun _ => Set.Icc (-B) B ∩ {y : ℝ | y - 1/2 ∈ Set.range ((↑) : ℤ → ℝ)}

lemma compact_box (B : ℝ) : IsCompact (box B) :=
  isCompact_univ_pi fun _ =>
    isCompact_Icc.inter_right (Real.isClosed_range_intCast.preimage (by fun_prop))

def supported (B : ℝ) : Set Laws := {μ | ∀ᵐ w ∂(μ : Measure Path), w ∈ box B}

lemma compact_supported (B : ℝ) : IsCompact (supported B) := by
  have H := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := fun _ => 0) (K := fun _ => box B)
    tendsto_const_nhds (fun _ => compact_box B) (.inr monotone_const)
  convert H using 1
  ext μ
  simp only [supported,Set.mem_setOf_eq, nonpos_iff_eq_zero,forall_const,
    ProbabilityMeasure.null_iff_toMeasure_null,ae_iff]
  rfl

def timeShift (k : ℤ) (x : Path) : Path := fun i => x (i+k)

def restrictPath (s : Set ℤ) (x : Path) := fun i : s => x i

lemma closed_stationary (k : ℤ) :
    IsClosed {μ : Laws | (μ : Measure Path).map (timeShift k) = (μ : Measure Path)} := by
  have hc : Continuous (timeShift k) := by unfold timeShift; fun_prop
  have h := isClosed_eq (ProbabilityMeasure.continuous_map hc) (continuous_id (X := Laws))
  simpa only [← ProbabilityMeasure.toMeasure_injective.eq_iff, ProbabilityMeasure.toMeasure_map,
    id_eq] using h

lemma closed_indep (s t : Set ℤ) :
    IsClosed {μ : Laws | IndepFun (restrictPath s) (restrictPath t) (μ : Measure Path)} := by
  have hs : Continuous (restrictPath s) := by unfold restrictPath; fun_prop
  have ht : Continuous (restrictPath t) := by unfold restrictPath; fun_prop
  have H := isClosed_eq (ProbabilityMeasure.continuous_map (hs.prodMk ht))
    (ProbabilityMeasure.continuous_prod.comp
      ((ProbabilityMeasure.continuous_map hs).prodMk (ProbabilityMeasure.continuous_map ht)))
  convert H using 1
  ext μ
  simp only [Set.mem_setOf_eq,Function.comp_apply]
  rw [indepFun_iff_map_prod_eq_prod_map_map hs.measurable.aemeasurable ht.measurable.aemeasurable]
  exact ⟨fun e => ProbabilityMeasure.toMeasure_injective e, fun e => congrArg (fun ν : ProbabilityMeasure ((s → ℝ) × (t → ℝ)) => ν.toMeasure) e⟩

def clip (B : ℝ) (i : ℤ) (w : Path) := max (-B) (min B (w i))

lemma clip_bound {B : ℝ} (hb : 0 ≤ B) (i : ℤ) (w : Path) : ‖clip B i w‖ ≤ B := by
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

lemma clip_eq {B : ℝ} {μ : Laws} (h : μ ∈ supported B) (i : ℤ) :
    clip B i =ᵐ[(μ : Measure Path)] fun w => w i := by
  filter_upwards [h] with w hw
  have H : w i ∈ Set.Icc (-B) B := (hw i (Set.mem_univ _)).1
  exact (congrArg (max (-B)) (min_eq_right H.2)).trans (max_eq_right H.1)

def feasible (B : ℝ) : Set Laws := supported B ∩
  ((⋂ k, {μ | (μ : Measure Path).map (timeShift k) = (μ : Measure Path)}) ∩
   (⋂ i, {μ | ∫ w, clip B i w ∂(μ : Measure Path) = 0}) ∩
   (⋂ (s : Set ℤ) (t : Set ℤ) (_h : ∀ i ∈ s, ∀ j ∈ t, 1 < |i - j|),
     {μ | IndepFun (restrictPath s) (restrictPath t) (μ : Measure Path)}))

lemma compact_feasible {B : ℝ} (hb : 0 ≤ B) : IsCompact (feasible B) := by
  refine (compact_supported B).inter_right (IsClosed.inter (IsClosed.inter
    (isClosed_iInter closed_stationary) (isClosed_iInter fun i => ?_))
    (isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ => closed_indep s t))
  exact isClosed_eq (ProbabilityMeasure.continuous_integral_of_continuous_of_norm_le B
    (f := clip B i) (by unfold clip; fun_prop) (clip_bound hb i)) continuous_const

lemma feasible_iff {B : ℝ} (μ : Laws) :
    μ ∈ feasible B ↔ Admissible (μ : Measure Path) (fun i w => w i) ∧
      ∀ᵐ w ∂(μ : Measure Path), |w 0| ≤ B := by
  simp only [feasible,Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq]
  constructor
  · rintro ⟨hs,⟨ht,hc⟩,hd⟩
    have H (i : ℤ) : ∀ᵐ w ∂(μ : Measure Path), |w i| ≤ B := by
      filter_upwards [hs] with w hw
      exact abs_le.mpr (hw i (Set.mem_univ _)).1
    refine ⟨⟨fun i => measurable_pi_apply _, ?_, ?_, ?_, ?_, hd⟩, H 0⟩
    · intro i
      filter_upwards [hs] with w hw
      obtain ⟨k,hk⟩ := (hw i (Set.mem_univ _)).2
      exact ⟨k,by linarith⟩
    · intro i
      exact MemLp.of_bound (measurable_pi_apply i).aestronglyMeasurable B
        (by simpa only [Real.norm_eq_abs] using H i)
    · intro i
      exact (integral_congr_ae (clip_eq hs i)).symm.trans (hc i)
    · intro k
      exact (ht k).trans Measure.map_id.symm
  · rintro ⟨h,hb⟩
    have ht (k : ℤ) : (μ : Measure Path).map (timeShift k) = (μ : Measure Path) :=
      (h.stationary k).trans Measure.map_id
    have hs : μ ∈ supported B := by
      have H (i : ℤ) : ∀ᵐ w ∂(μ : Measure Path), |w i| ≤ B := by
        have H' : ∀ᵐ w ∂(μ : Measure Path).map (timeShift i), |w 0| ≤ B := by
          rwa [ht i]
        simpa [timeShift] using ae_of_ae_map
          (show AEMeasurable (timeShift i) (μ : Measure Path) by exact (show Continuous (timeShift i) by unfold timeShift; fun_prop).measurable.aemeasurable) H'
      filter_upwards [ae_all_iff.mpr H, ae_all_iff.mpr h.halfInteger] with w hw ha
      intro i _
      obtain ⟨k,hk⟩ := ha i
      exact ⟨abs_le.mp (hw i),k,by linarith⟩
    exact ⟨hs,⟨ht,fun i => (integral_congr_ae (clip_eq hs i)).trans (h.centred i)⟩,h.oneDependent⟩

def second (B : ℝ) (i : ℤ) (μ : Laws) :=
  ∫ w, clip B 0 w * clip B i w ∂(μ : Measure Path)

lemma cont_second {B : ℝ} (hb : 0 ≤ B) (i : ℤ) : Continuous (second B i) := by
  apply ProbabilityMeasure.continuous_integral_of_continuous_of_norm_le (B*B)
  · unfold clip; fun_prop
  · intro w
    rw [norm_mul]
    exact mul_le_mul (clip_bound hb _ _) (clip_bound hb _ _) (norm_nonneg _) hb

lemma second_eq {B : ℝ} {μ : Laws} (h : μ ∈ feasible B) (i : ℤ) :
    second B i μ = ∫ w, w 0 * w i ∂(μ : Measure Path) :=
  integral_congr_ae ((clip_eq h.1 0).mul (clip_eq h.1 i))

theorem compact_rates {B : ℝ} (hb : 0 ≤ B) : IsCompact (rates B) := by
  let f := fun μ => second B 0 μ + 2 * second B 1 μ
  have hc : Continuous f := (cont_second hb 0).add (continuous_const.mul (cont_second hb 1))
  have he : rates B = f '' feasible B := by
    ext v
    constructor
    · rintro ⟨μ,hμ,h,hB,hv⟩
      let ν : Laws := ⟨μ,hμ⟩
      have hn : ν ∈ feasible B := (feasible_iff ν).mpr ⟨h,hB⟩
      refine ⟨ν,hn,?_⟩
      unfold f
      rw [second_eq hn,second_eq hn]
      exact (h.rate_eq hv).symm
    · rintro ⟨μ,hm,rfl⟩
      obtain ⟨h,hB⟩ := (feasible_iff μ).mp hm
      refine ⟨μ,inferInstance,h,hB,?_⟩
      unfold f
      rw [second_eq hm,second_eq hm]
      exact h.hasRate
  rw [he]
  exact (compact_feasible hb).image hc

theorem attained {B : ℝ} (hb : 0 ≤ B) (hne : (rates B).Nonempty) :
    IsLeast (rates B) (m B) := (compact_rates hb).isLeast_sInf hne

#print axioms attained
end LongRunVariance

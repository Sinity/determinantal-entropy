import LongRunVariance.Compact
import Mathlib.Algebra.Order.Group.MinMax

open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace LongRunVariance

def cut (B : ℝ) (x : Path) : Path := fun i => clip B i x

lemma measurable_cut (B : ℝ) : Measurable (cut B) := by
  unfold cut clip
  fun_prop

lemma odd_clip {B : ℝ} (hb : 0 ≤ B) (t : ℝ) :
    max (-B) (min B (-t)) = -max (-B) (min B t) := by
  simp only [max_def,min_def]
  split_ifs <;> linarith

lemma pair_contraction {B : ℝ} (hb : 0 ≤ B) (x : Path) :
    (cut B x 0 + cut B x 1)^2 ≤ (x 0 + x 1)^2 := by
  have H := abs_max_sub_max_le_max (-B) (min B (x 0)) (-B) (min B (-x 1))
  have G := abs_min_sub_min_le_max B (x 0) B (-x 1)
  simp only [sub_self,abs_zero,max_eq_right (abs_nonneg (_ : ℝ)),odd_clip hb,sub_neg_eq_add] at G H
  exact sq_le_sq.mpr (H.trans G)

variable {μ : Measure Path} [IsProbabilityMeasure μ] {B : ℝ}

lemma sym_cut (hb : 0 ≤ B) (hs : SignSymmetric μ) : SignSymmetric (μ.map (cut B)) := by
  let neg := fun x : Path => fun i => -x i
  have hn : Measurable neg := by unfold neg; fun_prop
  have he : neg ∘ cut B = cut B ∘ neg := by
    funext x i
    exact (odd_clip hb (x i)).symm
  change (μ.map (cut B)).map neg = _
  rw [Measure.map_map hn (measurable_cut B),he,← Measure.map_map (measurable_cut B) hn]
  exact congrArg (Measure.map (cut B)) hs

lemma cut_bound (hb : 0 ≤ B) (i : ℤ) :
    ∀ᵐ w ∂μ.map (cut B), ‖w i‖ ≤ B := by
  apply (ae_map_iff (measurable_cut B).aemeasurable (by measurability)).mpr
  exact ae_of_all _ (clip_bound hb i)

lemma cut_admissible (h : Admissible μ (fun i x => x i)) (hs : SignSymmetric μ)
    (hb : 0 ≤ B) (hl : ∃ k : ℤ, B = k + 1/2) :
    Admissible (μ.map (cut B)) (fun i x => x i) := by
  haveI : IsProbabilityMeasure (μ.map (cut B)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_cut B).aemeasurable).mpr inferInstance
  refine ⟨fun i => measurable_pi_apply _,?_,?_,?_,?_,?_⟩
  · intro i
    apply (ae_map_iff (measurable_cut B).aemeasurable ?_).mpr
    · filter_upwards [h.halfInteger i] with x hx
      obtain ⟨k,hk⟩ := hl
      change ∃ j : ℤ, max (-B) (min B (x i)) = j + 1/2
      rcases max_choice (-B) (min B (x i)) with e|e
      · exact ⟨-k-1,by push_cast; linarith⟩
      rw [e]
      rcases min_choice B (x i) with e|e
      · exact ⟨k,e.trans hk⟩
      · rwa [e]
    · simp only [Set.setOf_exists]
      exact MeasurableSet.iUnion fun _ => measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  · intro i
    exact MemLp.of_bound (measurable_pi_apply i).aestronglyMeasurable B (cut_bound hb i)
  · intro i
    let ν := μ.map (cut B)
    have H := integral_map (μ := ν) (show Measurable (fun x : Path => fun j => -x j) by
      fun_prop).aemeasurable (show AEStronglyMeasurable (fun x : Path => x i)
        (ν.map (fun x j => -x j)) from (measurable_pi_apply i).aestronglyMeasurable)
    rw [show ν.map (fun x j => -x j) = ν from sym_cut hb hs,integral_neg] at H
    exact eq_zero_of_neg_eq H.symm
  · intro k
    change (μ.map (cut B)).map (timeShift k) = (μ.map (cut B)).map id
    have mt : Measurable (timeShift k) := by unfold timeShift; fun_prop
    rw [Measure.map_id,Measure.map_map mt (measurable_cut B)]
    have he : timeShift k ∘ cut B = cut B ∘ timeShift k := rfl
    rw [he,← Measure.map_map (measurable_cut B) mt,
      show μ.map (timeShift k) = μ from (h.stationary k).trans Measure.map_id]
  · intro s t hst
    let f := fun (u : Set ℤ) (x : u → ℝ) (j : u) => max (-B) (min B (x j))
    have mf (u : Set ℤ) : Measurable (f u) := by unfold f; fun_prop
    have mm (u : Set ℤ) : Measurable (restrictPath u) := by unfold restrictPath; fun_prop
    have H : IndepFun (restrictPath s ∘ cut B) (restrictPath t ∘ cut B) μ :=
      (h.oneDependent s t hst).comp (mf s) (mf t)
    rw [indepFun_iff_map_prod_eq_prod_map_map ((mm s).comp (measurable_cut B)).aemeasurable
      ((mm t).comp (measurable_cut B)).aemeasurable] at H
    change IndepFun (restrictPath s) (restrictPath t) _
    rw [indepFun_iff_map_prod_eq_prod_map_map (mm s).aemeasurable (mm t).aemeasurable,
      Measure.map_map ((mm s).prodMk (mm t)) (measurable_cut B),
      Measure.map_map (mm s) (measurable_cut B),Measure.map_map (mm t) (measurable_cut B)]
    exact H

#print axioms cut_admissible

def pairSq (x : Path) := (x 0 + x 1)^2

lemma pair_l2 (h : Admissible μ (fun i x => x i)) : Integrable pairSq μ := by
  exact ((h.memLp 0).add (h.memLp 1)).integrable_sq

lemma pair_rate (h : Admissible μ (fun i x => x i)) {v : ℝ}
    (hv : HasRate μ (fun i x => x i) v) :
    (∫ x, pairSq x ∂μ) = v + Var[fun x : Path => x 0; μ] := by
  have E : pairSq = fun x : Path =>
      x 0 * x 0 + x 1 * x 1 + 2 * (x 0 * x 1) := by
    funext x
    unfold pairSq
    ring
  rw [E]
  dsimp only
  rw [integral_add (show Integrable (fun x : Path => x 0 * x 0 + x 1 * x 1) μ from (h.integrable_mul 0 0).add (h.integrable_mul 1 1))
    ((h.integrable_mul 0 1).const_mul 2),integral_add (h.integrable_mul 0 0) (h.integrable_mul 1 1),
    integral_const_mul,h.variance_zero,h.rate_eq hv,h.moment_self 1]
  ring

/-- Symmetric clipping raises the rate by at most the second moment removed.
This uses contraction on two adjacent coordinates and needs no fourth moment. -/
theorem clipped_rate (h : Admissible μ (fun i x => x i)) (hs : SignSymmetric μ)
    (hb : 0 ≤ B) (hl : ∃ k : ℤ, B = k + 1/2)
    {v : ℝ} (hv : HasRate μ (fun i x => x i) v) :
    ∃ v', HasRate (μ.map (cut B)) (fun i x => x i) v' ∧
      v' + Var[fun x : Path => x 0; μ.map (cut B)] ≤ v + Var[fun x : Path => x 0; μ] := by
  haveI : IsProbabilityMeasure (μ.map (cut B)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_cut B).aemeasurable).mpr inferInstance
  have h' := cut_admissible h hs hb hl
  refine ⟨_,h'.hasRate,?_⟩
  rw [← pair_rate h hv,← pair_rate h' h'.hasRate,
    integral_map (measurable_cut B).aemeasurable (pair_l2 h').aestronglyMeasurable]
  exact integral_mono ((pair_l2 h').comp_measurable (measurable_cut B)) (pair_l2 h)
    (pair_contraction hb)

#print axioms clipped_rate
end LongRunVariance

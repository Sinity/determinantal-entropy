import LongRunVariance.Compact
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.Probability.Independence.Process.Basic

open MeasureTheory ProbabilityTheory
noncomputable section
namespace LongRunVariance

/-- Finite output distributions. Repeated sites in a list represent the
same coordinate. Independence is required only on finite separated lists. -/
structure Windows where
  law : {I : Type} → [Fintype I] → (I → ℤ) → Measure (I → ℝ)
  prob : ∀ {I : Type} [Fintype I] (s : I → ℤ), IsProbabilityMeasure (law s)
  restrict : ∀ {I J : Type} [Fintype I] [Fintype J] (s : I → ℤ) (e : J → I),
    (law s).map (fun x => x ∘ e) = law (s ∘ e)
  shift : ∀ {I : Type} [Fintype I] (s : I → ℤ) (k : ℤ),
    law (fun i => s i + k) = law s
  flip : ∀ {I : Type} [Fintype I] (s : I → ℤ),
    (law s).map (fun x i => -x i) = law s
  separated : ∀ {I J : Type} [Fintype I] [Fintype J] (s : I → ℤ) (t : J → ℤ),
    (∀ i j, 1 < |s i - t j|) →
    (law (Sum.elim s t)).map (fun x => (x ∘ Sum.inl, x ∘ Sum.inr)) =
      (law s).prod (law t)

namespace Windows
variable (W : Windows)

def family (S : Finset ℤ) := W.law (fun i : S => i.val)

instance (S : Finset ℤ) : IsProbabilityMeasure (W.family S) := W.prob _

theorem consistent : IsProjectiveMeasureFamily (α := fun _ : ℤ => ℝ) W.family := by
  intro I J h
  exact (W.restrict (fun i : I => i.val) (fun j : J => ⟨j.val,h j.property⟩)).symm

def output : Measure Path := projectiveLimit W.family W.consistent

theorem lim : IsProjectiveLimit (α := fun _ : ℤ => ℝ) W.output W.family :=
  isProjectiveLimit_projectiveLimit W.consistent

instance : IsProbabilityMeasure W.output := W.lim.isProbabilityMeasure

lemma finite {I : Type} [Fintype I] (s : I → ℤ) :
    W.output.map (fun x => x ∘ s) = W.law s := by
  classical
  let S := Finset.univ.image s
  let e : I → S := fun i => ⟨s i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have h := W.restrict (fun i : S => i.val) e
  change (W.family S).map (fun x => x ∘ e) = W.law s at h
  have me : Measurable (fun x : S → ℝ => x ∘ e) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  have mr : Measurable (fun x : Path => fun i : S => x i.val) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  rw [← W.lim S] at h
  exact (Measure.map_map (μ := W.output) me mr).symm.trans h

theorem stationary (k : ℤ) : W.output.map (fun x i => x (i+k)) = W.output := by
  refine IsProjectiveLimit.unique ?_ W.lim
  intro S
  rw [Measure.map_map S.measurable_restrict (by fun_prop)]
  exact (W.finite (fun i : S => i.val + k)).trans (W.shift (fun i : S => i.val) k)

theorem symmetric : SignSymmetric W.output := by
  refine IsProjectiveLimit.unique ?_ W.lim
  intro S
  rw [Measure.map_map S.measurable_restrict (by fun_prop)]
  have h := W.flip (fun i : S => i.val)
  change (W.family S).map (fun x i => -x i) = W.family S at h
  have mf : Measurable (fun x : S → ℝ => fun i => -x i) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i).neg
  have mr : Measurable (fun x : Path => fun i : S => x i.val) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  rw [← W.lim S] at h
  exact (Measure.map_map (μ := W.output) mf mr).symm.trans (h.trans (W.lim S))

theorem separated_sets (s t : Set ℤ) (h : ∀ i ∈ s, ∀ j ∈ t, 1 < |i - j|) :
    IndepFun (fun x : Path => fun i : s => x i) (fun x => fun j : t => x j) W.output := by
  apply IndepFun.process_indepFun_process
    (X := fun i : s => fun x : Path => x i) (Y := fun j : t => fun x : Path => x j)
    (fun _ => measurable_pi_apply _) (fun _ => measurable_pi_apply _)
  intro I J
  let a := fun i : I => i.val.val
  let b := fun j : J => j.val.val
  have e := W.separated a b (fun i j => h _ i.val.property _ j.val.property)
  rw [← W.finite (Sum.elim a b),← W.finite a,← W.finite b,
    Measure.map_map (by unfold Function.comp; fun_prop) (by unfold Function.comp; fun_prop)] at e
  have ma : Measurable (fun x : Path => x ∘ a) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (a i)
  have mb : Measurable (fun x : Path => x ∘ b) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (b i)
  exact (indepFun_iff_map_prod_eq_prod_map_map ma.aemeasurable mb.aemeasurable).mpr e

#print axioms finite
#print axioms stationary
#print axioms symmetric
#print axioms separated_sets
end Windows
end LongRunVariance

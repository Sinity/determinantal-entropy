import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
namespace Extraction
open MeasureTheory Filter
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [NeZero μ]

lemma pos_integral {f : X → ℝ} (hi : Integrable f μ) (hp : ∀ᵐ x ∂μ, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  have hn : 0 ≤ᵐ[μ] f := hp.mono fun _ h => h.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) fun h => ?_
  have eq := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp h.symm
  obtain ⟨x,hx,he⟩ := (hp.and eq).exists
  exact hx.ne' he

variable [SigmaFinite μ] [NullSingletonClass μ] [MeasurableEq X]

/-- The two inequalities suffice because points outside the chosen interval
may also contribute to the one-point and anchor correlations. -/
theorem marginal_nonzero (p : X → X → ℝ) (u : X → ℝ) (d : ℝ)
    (hp : ∀ x y, x ≠ y → 0 < p x y)
    (hu : ∀ᵐ x ∂μ, Integrable (p x) μ ∧ (∫ y, p x y ∂μ) ≤ u x)
    (hd : Integrable u μ) (hl : (∫ x, u x ∂μ) ≤ 2*d) :
    0 < d ∧ (∀ᵐ x ∂μ, u x ≠ 0) ∧
      ∀ᵐ z ∂Measure.pi (fun _ : Fin 2 => μ), p (z 0) (z 1) ≠ 0 := by
  have one : ∀ᵐ x ∂μ, 0 < u x := by
    filter_upwards [hu] with x hx
    exact (pos_integral hx.1 ((μ.ae_ne x).mono fun y hy => hp x y hy.symm)).trans_le hx.2
  have two : ∀ᵐ z ∂μ.prod μ, z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun z : X × X => z.1 ≠ z.2) (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    exact Eventually.of_forall fun x => (μ.ae_ne x).mono fun _ h => h.symm
  refine ⟨by linarith [pos_integral hd one],one.mono fun _ h => h.ne',?_⟩
  filter_upwards [(measurePreserving_finTwoArrow μ).quasiMeasurePreserving.ae two] with z hz
  exact (hp _ _ hz).ne'

#print axioms marginal_nonzero
end Extraction

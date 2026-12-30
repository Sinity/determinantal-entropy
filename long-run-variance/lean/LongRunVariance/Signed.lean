import LongRunVariance.PathLaw
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section
namespace LongRunVariance.Symbol
open MeasureTheory

variable {V X I : Type} [Countable X] [Fintype I]

def fiberMass (w : V → ℝ) (out : V → X) (x : X) :=
  ∑' v : out ⁻¹' {x}, w v

/-- A signed input with nonnegative mass on each output fiber has a
probability law with the same Fourier transform on output observables.
No positivity of the original summands is used. -/
theorem signed_image (w : V → ℝ) (out : V → X) (embed : X → I → ℝ)
    (one : HasSum w 1) (pos : ∀ x, 0 ≤ fiberMass w out x)
    (f : StrongDual ℝ (I → ℝ) → ℂ)
    (fourier : ∀ L, HasSum (fun v =>
      w v • Complex.exp (L (embed (out v)) * Complex.I)) (f L)) :
    HasLaw f := by
  let m := fiberMass w out
  have total : HasSum m 1 := one.tsum_fiberwise out
  refine ⟨Measure.sum (fun x => ENNReal.ofReal (m x) • Measure.dirac (embed x)),
    total.isProbabilityMeasure_sum_dirac pos,?_⟩
  intro L
  rw [charFunDual_apply,integral_sum_dirac (by simp),← ((fourier L).tsum_fiberwise out).tsum_eq]
  apply tsum_congr
  intro x
  rw [ENNReal.toReal_ofReal (pos x)]
  change (∑' v : out ⁻¹' {x}, (w ∘ Subtype.val) v) • Complex.exp (L (embed x) * Complex.I) = _
  rw [← (one.summable.subtype (fun v => v ∈ out ⁻¹' {x})).tsum_smul_const]
  apply tsum_congr
  intro v
  simp only [Function.comp_apply]
  have e : out v.val = x := v.property
  rw [e]

#print axioms signed_image
end LongRunVariance.Symbol

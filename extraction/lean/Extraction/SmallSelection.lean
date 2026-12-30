import Extraction.Fubini
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

noncomputable section
namespace Extraction
open MeasureTheory Matrix
variable {X : Type} [MeasurableSpace X]

/-- A scalar kernel for a law with at most one point. No self-adjointness
is imposed in the question, so the kernel may be constant along rows. -/
theorem small_kernel (f : X → ℝ) (hf : Measurable f) :
    ∃ K : X → X → ℂ, Measurable (Function.uncurry K) ∧ Measurable (fun x => K x x) ∧
      (∀ x, minor K ![x] = (f x : ℂ)) ∧
      ∀ n : ℕ, ∀ z : Fin (n+2) → X, minor K z = 0 := by
  refine ⟨fun x _ => f x,?_,?_,?_,?_⟩
  · exact Complex.continuous_ofReal.measurable.comp (hf.comp measurable_fst)
  · exact Complex.continuous_ofReal.measurable.comp hf
  · intro x
    rw [minor,det_unique]
    rfl
  · intro n z
    unfold minor
    apply det_zero_of_column_eq (show (0 : Fin (n+2)) ≠ 1 by exact zero_ne_one)
    intro k
    rfl

#print axioms small_kernel
end Extraction

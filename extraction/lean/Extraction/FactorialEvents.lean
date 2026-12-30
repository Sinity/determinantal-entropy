import Extraction.Extensions
import Extraction.Events

noncomputable section
namespace Extraction
open MeasureTheory Set List
variable {j m : ℕ}

def lastLabels (h : j ≤ m) : Fin j ↪ Fin m where
  toFun i := ⟨m-j+i.val,by omega⟩
  inj' := by
    intro i k he
    have := congrArg Fin.val he
    simp at this
    exact Fin.ext this

/-- Expected number of ordered j-tuples of different selected ranks
whose coordinates lie in a measurable event. -/
def factorialMoment (I : List Bool) (w : ℝ → ℝ) (S : Set (Tuple j)) :=
  (totalMass I.length w)⁻¹ * ∑ e : Fin j ↪ Fin (I.count true),
    ∫ v in (fun v => selected I v ∘ e) ⁻¹' S, ordered w v

theorem correlation_event (I : List Bool) (w : ℝ → ℝ) (hw : Measurable w)
    (moment : ∀ i ≤ 2*(I.length-1), Integrable (fun z : ℝ => z^i * w z))
    (mass : 0 < totalMass I.length w) (S : Set (Tuple j)) (hs : MeasurableSet S) :
    (∫ a in S, correlations I w j a) = factorialMoment I w S := by
  by_cases h : j ≤ I.count true
  · let f (e : Fin j ↪ Fin (I.count true)) :=
      ∫ v in (fun v => selected I v ∘ e) ⁻¹' S, ordered w v
    have eq := Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin (I.count true))))
      (fun σ => f (labelsAfter σ (lastLabels h)))
    apply mul_left_cancel₀ (by positivity : ((I.count true-j).factorial : ℝ) ≠ 0)
    rw [factorial_event I w hw moment mass h S hs]
    change _ * (∑ σ : Equiv.Perm (Fin (I.count true)), f (labelsAfter σ⁻¹ (lastLabels h))) =
      _ * (_ * ∑ e, f e)
    erw [eq]
    rw [sum_labels f _ h,mul_left_comm]
  haveI : IsEmpty (Fin j ↪ Fin (I.count true)) := ⟨fun e => h (by
    simpa using Fintype.card_le_of_injective e e.injective)⟩
  simp [correlations,h,factorialMoment]

#print axioms correlation_event
end Extraction

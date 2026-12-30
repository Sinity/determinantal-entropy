import LongRunVariance.SymbolLocal

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Function

def symbolLine (n : ℕ) (R θ x : ℝ) :=
  stepSymbol n R (4*π*(x:ℂ)-θ*Complex.I)

lemma symbol_period {R : ℝ} (hr : 1 ≤ R) (n : ℕ) :
    Periodic (stepSymbol n R) (4*π) := by
  intro z
  rw [show z+4*π = z+2*π+2*π by ring,symbol_anti hr,symbol_anti hr,neg_neg]

lemma line_period {R : ℝ} (hr : 1 ≤ R) (n : ℕ) (θ : ℝ) :
    Periodic (symbolLine n R θ) 1 := by
  intro x
  rw [symbolLine,symbolLine,Complex.ofReal_add,Complex.ofReal_one,mul_add,mul_one,
    add_sub_right_comm,symbol_period hr n]

lemma line_cont {R θ : ℝ} (hr : 1 ≤ R) (n : ℕ) (hθ : |θ| ≤ 2/R) :
    Continuous (symbolLine n R θ) := by
  have g : Continuous (fun x : ℝ => 4*π*(x:ℂ)-θ*Complex.I) := by fun_prop
  exact continuous_iff_continuousAt.mpr fun x =>
    (symbol_diff hr n (z := 4*π*(x:ℂ)-θ*Complex.I) (by simpa using hθ)).continuousAt.comp (f := fun x : ℝ => 4*π*(x:ℂ)-θ*Complex.I)
      (g.continuousAt (x := x))

def symbolWave {R θ : ℝ} (hr : 1 ≤ R) (n : ℕ) (hθ : |θ| ≤ 2/R) : Wave :=
  ⟨AddCircle.liftIco 1 0 (symbolLine n R θ),
    AddCircle.liftIco_continuous (line_period hr n θ 0).symm (line_cont hr n hθ).continuousOn⟩

lemma symbol_lift {R θ : ℝ} (hr : 1 ≤ R) (n : ℕ) (hθ : |θ| ≤ 2/R) (x : ℝ) :
    symbolWave hr n hθ (x : AddCircle (1:ℝ)) = symbolLine n R θ x :=
  AddCircle.liftIco_coe_apply_of_periodic (line_period hr n θ) 0 x

#print axioms symbol_lift
end
end LongRunVariance.Symbol.Propagation

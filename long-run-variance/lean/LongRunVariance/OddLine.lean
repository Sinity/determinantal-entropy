import LongRunVariance.RealLine
import LongRunVariance.ContourShift

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory
open scoped ComplexConjugate

def halfTurn : Torus := ↑(1/2:ℝ)

lemma half_character (j : ℤ) : AddCircle.fourier (j+j) halfTurn = 1 := by
  rw [AddCircle.fourier_add,← character_sum,
    show halfTurn+halfTurn = 0 by
      rw [halfTurn,← AddCircle.coe_add,show (1:ℝ)/2+1/2 = 1 by norm_num,AddCircle.coe_period],
    AddCircle.fourier_eval_zero]

lemma coeff_half (f : Wave) (h : ∀ x, f (x+halfTurn) = -f x) (j : ℤ) :
    coeff (j+j) f = 0 := by
  let g (x : Torus) := AddCircle.fourier (-(j+j)) x * f x
  have a (x : Torus) : g (x+halfTurn) = -g x := by
    unfold g
    rw [h,character_sum,neg_add,half_character,mul_one,mul_neg]
  have e := integral_add_right_eq_self g halfTurn (μ := AddCircle.haarAddCircle)
  simp_rw [a] at e
  rw [integral_neg] at e
  change (∫ x, g x ∂AddCircle.haarAddCircle) = 0
  exact neg_eq_self.mp e

lemma line_even_coeff {R : ℝ} (hr : 1 ≤ R) (n : ℕ) (j : ℤ) :
    coeff (-j) (realLine hr n) = coeff j (realLine hr n) := by
  apply coeff_reflect
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ y =>
    change realLine hr n (-(y : Torus)) = realLine hr n (y : Torus)
    rw [← AddCircle.coe_neg,realLine,symbol_lift,symbol_lift,line_even]

lemma line_real_coeff {R : ℝ} (hr : 1 ≤ R) (n : ℕ) (j : ℤ) :
    ((coeff j (realLine hr n)).re:ℂ) = coeff j (realLine hr n) := by
  apply Complex.conj_eq_iff_re.mp
  apply Eq.trans _ (line_even_coeff hr n j)
  apply coeff_conj
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ y =>
    rw [realLine,symbol_lift,line_real]

lemma line_half_coeff {R : ℝ} (hr : 1 ≤ R) (n : ℕ) (j : ℤ) :
    coeff (j+j) (realLine hr n) = 0 := by
  apply coeff_half
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ y =>
    change realLine hr n ((y : Torus)+halfTurn) = -realLine hr n (y : Torus)
    rw [halfTurn,← AddCircle.coe_add,realLine,symbol_lift,symbol_lift,line_anti hr]

#print axioms line_real_coeff
#print axioms line_half_coeff
end
end LongRunVariance.Symbol.Propagation

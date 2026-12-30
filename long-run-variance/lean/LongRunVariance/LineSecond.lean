import LongRunVariance.SymbolRestriction
import LongRunVariance.ModeDerivative

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

namespace LineBound
variable {n : ℕ} {R B : ℝ} (h : LineBound n R B)

lemma first_modes (x : ℝ) :
    (∑' j, modeTerm (onOdd (stepMass h.scale.large n)) 1 j x) = deriv (stepSymbol n R) x := by
  have p := h.scale.rpos
  have e : (fun y => ∑' j, modeTerm (onOdd (stepMass h.scale.large n)) 0 j y) =
      fun y : ℝ => stepSymbol n R y := by
    funext y
    simpa only [modeTerm,pow_zero,mul_one,tilt_zero,Complex.ofReal_zero,zero_mul,sub_zero]
      using h.eval_shift (θ := 0) (by rw [abs_zero]; positivity) y
  have a := h.derive_modes 0 x
  rw [e] at a
  exact a.unique (symbol_real_deriv h.scale.large n x)

lemma second_modes : HasSum (fun j => modeTerm (onOdd (stepMass h.scale.large n)) 2 j 0)
    (iteratedDeriv 2 (stepSymbol n R) 0) := by
  have a := h.derive_modes 1 0
  rw [funext h.first_modes] at a
  rw [← a.unique (symbol_second h.scale.large n)]
  exact (h.mode_sum 2 0).hasSum

lemma moment_identity :
    HasSum (fun i => stepMass h.scale.large n i * step i ^ 2)
      (-(iteratedDeriv 2 (stepSymbol n R) 0).re) := by
  have g : HasSum (fun j : ℤ => onOdd (stepMass h.scale.large n) j *
      (((j:ℂ)/2)^2)) (-iteratedDeriv 2 (stepSymbol n R) 0) := by
    simpa only [modeTerm,zero_mul,phase,Complex.ofReal_zero,Complex.exp_zero,mul_one,
      mul_pow,Complex.I_sq,mul_neg,neg_neg] using h.second_modes.neg
  have e := Complex.reCLM.hasSum (odd_restrict _ g)
  have b (i : ℤ) : (embedOdd i:ℂ)/2 = (step i:ℂ) := by
    unfold embedOdd step
    push_cast
    ring
  simpa only [b,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.reCLM_apply,
    Complex.ofReal_re,Complex.neg_re] using e

theorem second_moment {J : ℝ} (u : LocalSymbol n R J) :
    ∃ v : ℝ, HasSum (fun i => stepMass h.scale.large n i * step i ^ 2) v ∧ v ≤ 2*J/n := by
  refine ⟨_,h.moment_identity,?_⟩
  exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (symbol_cauchy h.scale u))

#print axioms second_moment
end LineBound
end
end LongRunVariance.Symbol.Propagation

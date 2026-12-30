import LongRunVariance.WeightedJet

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def expCap (A : ℝ) : ℕ → ℝ
  | 0 => exp A
  | m+1 => exp A + 2^m*expCap A m*A

lemma expCap_pos {A : ℝ} (a : 0 ≤ A) (m : ℕ) : 0 < expCap A m := by
  induction m with
  | zero => exact exp_pos _
  | succ m ih => rw [expCap]; positivity

lemma deriv_exp_fun {f : ℝ → ℂ} {m : ℕ} (h : ContDiff ℝ (m+1 : ℕ) f) :
    deriv (fun y => Complex.exp (f y)) = (fun y => Complex.exp (f y)) * deriv f := by
  funext y
  exact ((h.differentiable (by simp) y).hasDerivAt.cexp).deriv

theorem JetCap.exponential {m : ℕ} {x r A : ℝ} {f : ℝ → ℂ}
    (h : JetCap m x r A f) (p : 0 < r) :
    JetCap m x r (expCap A m) (fun y => Complex.exp (f y)) := by
  induction m with
  | zero =>
    refine ⟨h.smooth.cexp,(expCap_pos h.nonneg _).le,?_⟩
    intro i hi
    rw [show i = 0 by omega,pow_zero,one_mul,iteratedDeriv_zero,Complex.norm_exp,expCap]
    exact exp_le_exp.mpr ((Complex.re_le_norm _).trans h.value)
  | succ m ih =>
    have a := h.nonneg
    have q := expCap_pos a m
    refine ⟨h.smooth.cexp,(expCap_pos a _).le,?_⟩
    intro i hi
    cases i with
    | zero =>
      rw [pow_zero,one_mul,iteratedDeriv_zero,Complex.norm_exp,expCap]
      exact (exp_le_exp.mpr ((Complex.re_le_norm _).trans h.value)).trans
        (le_add_of_nonneg_right (by positivity))
    | succ i =>
      have g := ((ih (h.lower (Nat.le_succ m))).mul (h.derivative p) p.le).bound i (by omega)
      rw [iteratedDeriv_succ',deriv_exp_fun h.smooth,pow_succ,mul_right_comm,expCap]
      apply (mul_le_mul_of_nonneg_right g p.le).trans
      rw [mul_assoc,div_mul_cancel₀ _ p.ne']
      exact le_add_of_nonneg_left (exp_pos _).le

#print axioms JetCap.exponential
end
end LongRunVariance.Symbol.Propagation

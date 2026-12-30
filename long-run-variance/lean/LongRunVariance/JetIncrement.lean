import LongRunVariance.JetExponential

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma exp_increment {z : ℂ} {A : ℝ} (h : ‖z‖ ≤ A) :
    ‖Complex.exp z - 1‖ ≤ (exp A + 2)*‖z‖ := by
  rcases le_total ‖z‖ 1 with a|a
  · exact (Complex.norm_exp_sub_one_le a).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (exp_pos A).le) (norm_nonneg _))
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_exp,norm_one]
  exact (add_le_add (exp_le_exp.mpr ((Complex.re_le_norm _).trans h))
    (by norm_num : (1:ℝ) ≤ 2)).trans (le_mul_of_one_le_right (by positivity) a)

def incrementCap (m : ℕ) (A : ℝ) := exp A + 2 + 2^m*expCap A m

lemma incrementCap_pos (m : ℕ) {A : ℝ} (a : 0 ≤ A) : 0 < incrementCap m A := by
  have g := expCap_pos a m
  unfold incrementCap
  positivity

theorem JetCap.increment {m : ℕ} {x r A B : ℝ} {f : ℝ → ℂ}
    (h : JetCap (m+1) x r B f) (p : 0 < r) (u : B ≤ A) :
    JetCap (m+1) x r (incrementCap m A * B) (fun y => Complex.exp (f y) - 1) := by
  have a := h.nonneg.trans u
  have q := expCap_pos a m
  refine ⟨h.smooth.cexp.sub contDiff_const,mul_nonneg (incrementCap_pos m a).le h.nonneg,?_⟩
  intro i hi
  cases i with
  | zero =>
    rw [pow_zero,one_mul,iteratedDeriv_zero]
    exact (exp_increment (h.value.trans u)).trans
      (mul_le_mul (le_add_of_nonneg_right (by positivity : 0 ≤ 2^m*expCap A m))
        h.value (norm_nonneg _) (incrementCap_pos _ a).le)
  | succ i =>
    have g := ((((h.lower (Nat.le_succ m)).mono u).exponential p).mul (h.derivative p) p.le).bound
      i (by omega)
    rw [iteratedDeriv_succ',deriv_sub_const_fun,deriv_exp_fun h.smooth,pow_succ,mul_right_comm]
    apply (mul_le_mul_of_nonneg_right g p.le).trans
    rw [mul_assoc,div_mul_cancel₀ _ p.ne']
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) h.nonneg

#print axioms JetCap.increment
end
end LongRunVariance.Symbol.Propagation

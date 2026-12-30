import LongRunVariance.LineTotal

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def modeTerm (a : ℤ → ℂ) (m : ℕ) (j : ℤ) (x : ℝ) :=
  a j * ((j:ℂ)/2*Complex.I)^m * phase (x*((j:ℝ)/2))

lemma mode_deriv (a : ℤ → ℂ) (m : ℕ) (j : ℤ) (x : ℝ) :
    HasDerivAt (modeTerm a m j) (modeTerm a (m+1) j x) x := by
  have g := (((((hasDerivAt_id' x).mul_const ((j:ℝ)/2)).ofReal_comp).mul_const
    Complex.I).cexp).const_mul (a j * ((j:ℂ)/2*Complex.I)^m)
  simp only [one_mul,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_intCast] at g
  unfold modeTerm phase
  convert g using 1
  <;> push_cast
  <;> rw [pow_succ]
  <;> ring

lemma mode_norm (a : ℤ → ℂ) (m : ℕ) (j : ℤ) (x : ℝ) :
    ‖modeTerm a m j x‖ ≤ |(j:ℝ)|^m*‖a j‖ := by
  rw [modeTerm,norm_mul,phase_norm,mul_one,norm_mul,norm_pow,norm_mul,Complex.norm_I,
    mul_one,norm_div,Complex.norm_intCast,Complex.norm_ofNat,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (div_le_self (abs_nonneg _) (by norm_num)) _) (norm_nonneg _)

namespace LineBound
variable {n : ℕ} {R B : ℝ} (h : LineBound n R B)

lemma mode_sum (m : ℕ) (x : ℝ) :
    Summable (fun j => modeTerm (onOdd (stepMass h.scale.large n)) m j x) := by
  have p := h.scale.rpos
  have g := h.moments (θ := 0) (by rw [abs_zero]; positivity) m
  rw [tilt_zero] at g
  exact Summable.of_norm_bounded g (fun j => mode_norm _ _ _ _)

lemma derive_modes (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y => ∑' j, modeTerm (onOdd (stepMass h.scale.large n)) m j y)
      (∑' j, modeTerm (onOdd (stepMass h.scale.large n)) (m+1) j x) x := by
  have p := h.scale.rpos
  have g := h.moments (θ := 0) (by rw [abs_zero]; positivity) (m+1)
  rw [tilt_zero] at g
  exact hasDerivAt_tsum g (mode_deriv _ m) (mode_norm _ (m+1)) (h.mode_sum m 0) x

#print axioms derive_modes
end LineBound
end
end LongRunVariance.Symbol.Propagation

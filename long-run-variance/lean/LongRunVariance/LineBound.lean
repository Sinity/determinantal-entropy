import LongRunVariance.StepMass

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

structure LineBound (n : ℕ) (R B : ℝ) : Prop where
  scale : SymbolScale n R
  positive : 0 ≤ B
  bound : ∀ z : ℂ, |z.im| ≤ 2/R → ‖stepSymbol n R z‖ ≤ B

namespace LineBound
variable {n : ℕ} {R B : ℝ} (h : LineBound n R B)

lemma wave {θ : ℝ} (hθ : |θ| ≤ 2/R) : ‖symbolWave h.scale.large n hθ‖ ≤ B := by
  apply (ContinuousMap.norm_le _ h.positive).mpr
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ y =>
    rw [symbol_lift,symbolLine]
    exact h.bound _ (by simpa using hθ)

lemma mode {θ : ℝ} (hθ : |θ| ≤ 2/R) (j : ℤ) :
    factor θ j * ‖onOdd (stepMass h.scale.large n) j‖ ≤ B := by
  have g := (coeff_norm _ j).trans (h.wave hθ)
  rw [← twist_coeff,twist,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (show 0 < factor θ j from exp_pos _)] at g
  exact g

theorem decay (j : ℤ) : ‖onOdd (stepMass h.scale.large n) j‖ ≤ B*exp (-|(j:ℝ)|/R) := by
  have p := h.scale.rpos
  have g : exp (|(j:ℝ)|/R) * ‖onOdd (stepMass h.scale.large n) j‖ ≤ B := by
    rcases le_total 0 (j:ℝ) with a|a
    · rw [abs_of_nonneg a,show (j:ℝ)/R = 2/R*((j:ℝ)/2) by ring]
      exact h.mode (abs_of_pos (by positivity : 0 < 2/R)).le j
    · rw [abs_of_nonpos a,show -(j:ℝ)/R = -(2/R)*((j:ℝ)/2) by ring]
      exact h.mode (θ := -(2/R)) (by rw [abs_neg,abs_of_pos (by positivity : 0 < 2/R)]) j
  rw [neg_div,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  exact g

theorem tail (i : ℤ) : |stepMass h.scale.large n i| ≤ B*exp (-2*|step i|/R) := by
  have g := h.decay (embedOdd i)
  rw [odd_eq,Complex.norm_real,Real.norm_eq_abs,show (embedOdd i:ℝ) = 2*step i by
    unfold embedOdd step; push_cast; ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    ← neg_mul] at g
  exact g

#print axioms tail
end LineBound
end
end LongRunVariance.Symbol.Propagation

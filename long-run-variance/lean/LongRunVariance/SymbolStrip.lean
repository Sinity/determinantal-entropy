import LongRunVariance.StepSymbol
import LongRunVariance.LatticeRate

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

structure SymbolScale (n : ℕ) (R : ℝ) : Prop where
  size : 1 ≤ (n:ℝ)
  large : 1 ≤ R
  cost : latticeCost R ≤ 1/((n:ℝ)*R^8)

namespace SymbolScale
variable {n : ℕ} {R : ℝ} (h : SymbolScale n R)
include h

lemma pos : 0 < (n:ℝ) := zero_lt_one.trans_le h.size
lemma rpos : 0 < R := zero_lt_one.trans_le h.large

lemma small : latticeCost R ≤ 1/(n:ℝ) :=
  h.cost.trans (one_div_le_one_div_of_le h.pos
    (le_mul_of_one_le_right h.pos.le (one_le_pow₀ h.large)))

lemma tiny : latticeCost R ≤ 1/((n:ℝ)*R^2) :=
  h.cost.trans (one_div_le_one_div_of_le (mul_pos h.pos (pow_pos h.rpos _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.large (by decide)) h.pos.le))

lemma unit : latticeCost R ≤ 1 := h.small.trans ((div_le_one h.pos).mpr h.size)

lemma factor {z : ℂ} (hz : |z.im| ≤ 2/R) : ‖latticeFactor R z‖ ≤ exp (1/(n:ℝ)) := by
  apply (lattice_norm h.large h.unit hz).trans
  rw [add_comm]
  exact (add_le_add_left h.small _).trans (add_one_le_exp _)

end SymbolScale

theorem symbol_strip : ∃ D : ℝ, 0 ≤ D ∧ ∀ (n : ℕ) (R : ℝ), SymbolScale n R →
    ∀ z : ℂ, |z.im| ≤ 2/R → ‖stepSymbol n R z‖ ≤ exp (D/n) := by
  obtain ⟨K,k,g⟩ := center_strip
  refine ⟨1+K,by linarith,?_⟩
  intro n R h z hz
  rw [stepSymbol,norm_mul,Complex.norm_exp,Complex.div_natCast_re,add_div,exp_add]
  exact mul_le_mul (h.factor hz)
    (exp_le_exp.mpr (div_le_div_of_nonneg_right (g R h.large z hz) h.pos.le))
    (exp_pos _).le (exp_pos _).le

#print axioms symbol_strip
end
end LongRunVariance.Symbol.Propagation

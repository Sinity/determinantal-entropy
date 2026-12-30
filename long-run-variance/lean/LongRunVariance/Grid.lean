import LongRunVariance.Charge

noncomputable section
namespace LongRunVariance.Symbol
open Real

lemma cubic_tail {R : ℝ} (hr : 0 < R) (u : ℝ) :
    |u|^3 * exp (-|u|/(2*R)) ≤ (12*R)^3 * exp (-|u|/(4*R)) := by
  have g : |u|/(12*R) ≤ exp (|u|/(12*R)) := by linarith [add_one_le_exp (|u|/(12*R))]
  have e := pow_le_pow_left₀ (by positivity) g 3
  rw [div_pow,← exp_nat_mul] at e
  have h := (div_le_iff₀ (by positivity : 0 < (12*R)^3)).mp e
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq
  rw [mul_comm (exp _) _,mul_assoc,← exp_add]
  norm_num
  <;> ring_nf <;> simp

def gridCost (R : ℝ) (i : ℤ) := |(i:ℝ)/2|^3 * exp (-|(i:ℝ)/2|/(2*R))

theorem grid_sum {R : ℝ} (hr : 1 ≤ R) :
    ∃ a ≤ 31104*R^4, HasSum (gridCost R) a := by
  have hp : 0 < R := by linarith
  obtain ⟨B,hb,h⟩ := slot_bound (show 0 < 4*R/3 by positivity)
  have f : Function.Injective (Sum.inr : ℤ → Slot) := Sum.inr_injective
  have g := h.summable.comp_injective f
  have z := tsum_comp_le_tsum_of_inj h.summable (residual_pos _) f
  have le (i : ℤ) : gridCost R i ≤ (12*R)^3 * residual (4*R/3) (.inr i) := by
    refine (cubic_tail hp ((i:ℝ)/2)).trans_eq ?_
    simp only [residual,Sum.elim_inr,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring_nf
  have t := Summable.of_nonneg_of_le (fun i => by unfold gridCost; positivity) le
    (g.mul_left ((12*R)^3))
  refine ⟨_,(t.tsum_le_tsum le (g.mul_left _)).trans ?_,t.hasSum⟩
  rw [tsum_mul_left]
  have lt : B ≤ 18*R := by linarith
  apply (mul_le_mul_of_nonneg_left (z.trans (h.tsum_eq.trans_le lt))
    (by positivity : 0 ≤ (12*R)^3)).trans_eq
  ring

#print axioms grid_sum
end LongRunVariance.Symbol

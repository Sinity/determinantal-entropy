import LongRunVariance.BroadSmall
import LongRunVariance.BroadBudget

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Filter

def freePrice (H ε Z : ℝ) := ε*H+(H+1)*(2*Z)
def stepPrice (H N R L : ℝ) := 62208*H*N*R^4/L^3

def priceC (H J : ℝ) := 62208000*H*H*34^2 + J*H^2 +
  (H+1)*2*H + (H*H+1)*2 + discardC + H*H*34^2*discardC

lemma scaled_price {t H J Q R Z : ℝ} (ht : 0 < t) (hh : 0 ≤ H) (hr : 1 ≤ R)
    (q : t*Q ≤ 62208000*H/R^8) (z : t*Z ≤ 1/R^8) :
    t*unitLoss (freePrice H (J/(t*R^2)) Z) Q H R Z ≤ priceC H J/R^2 := by
  have hp : 0 < R := by linarith
  have c := discardC_nonneg
  have a : t*Q*R^2 ≤ 62208000*H*(1/R^2) := by
    apply (mul_le_mul_of_nonneg_right q (sq_nonneg _)).trans
    rw [show 62208000*H/R^8*R^2 = 62208000*H*(1/R^8*R^2) by ring]
    exact mul_le_mul_of_nonneg_left (sixth_small hr) (by positivity)
  have b := z.trans (eighth_small hr)
  have d := (mul_le_mul_of_nonneg_right z (sq_nonneg R)).trans (sixth_small hr)
  have e : t*(J/(t*R^2)) = J/R^2 := by field_simp
  have f := mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ H*34^2)
  have g := mul_le_mul_of_nonneg_right b
    (by positivity : 0 ≤ (H+1)*2*H+(H*H+1)*2+discardC)
  have i := mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ H*H*34^2*discardC)
  unfold unitLoss freePrice priceC
  convert add_le_add (add_le_add f g) (add_le_add i (mul_le_mul_of_nonneg_right e.le (sq_nonneg H))) using 1 <;> ring

lemma price_eventual (H J : ℝ) :
    ∀ᶠ t : ℕ in atTop, priceC H J/(100*log t)^2 ≤ 1/2 := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (max 1 (2*priceC H J)))] with t h
  change max 1 (2*priceC H J) ≤ log t at h
  obtain ⟨hl,hd⟩ := max_le_iff.mp h
  have hp : 0 < log t := by linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

#print axioms scaled_price
#print axioms price_eventual
end
end LongRunVariance.Symbol.Propagation

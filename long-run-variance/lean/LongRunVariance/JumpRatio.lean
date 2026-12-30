import LongRunVariance.HalfBroad
import LongRunVariance.BroadReplace

namespace LongRunVariance.Symbol
noncomputable section
open Real

def jumpRatio (T : ℝ) (r i j : ℤ) := halfBroad T (r-i+j) / halfBroad T r

theorem jump_ratio {T : ℝ} (ht : 1 ≤ T) (r i j : ℤ) :
    jumpRatio T r i j = ratio ((r:ℝ)/2/T)
      (fun p q => (-1/T)*((p:ℝ)/2)+(1/T)*((q:ℝ)/2)) i j := by
  have p := mul_pos (by linarith : 0 < T) lower_pos
  have z := (p.trans_le (normalizer_lower ht)).ne'
  simp only [jumpRatio,halfBroad,ratio,Int.cast_add,Int.cast_sub]
  rw [div_div_div_cancel_right₀ z]
  congr 2
  ring

theorem jump_weight {T : ℝ} (ht : 1 ≤ T) (r i j k : ℤ) (h : 2*k+1 = r-i+j) :
    broad T k = halfBroad T r * jumpRatio T r i j := by
  rw [jumpRatio,mul_div_cancel₀ _ (halfBroad_pos ht r).ne',← h]
  simp only [halfBroad,broad,raw,step,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one]
  rw [show (2*(k:ℝ)+1)/2 = (k:ℝ)+1/2 by ring]

#print axioms jump_ratio
#print axioms jump_weight
end
end LongRunVariance.Symbol

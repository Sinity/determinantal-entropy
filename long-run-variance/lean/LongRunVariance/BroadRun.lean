import LongRunVariance.RunControl
import LongRunVariance.PairControl

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def broadLoss (A B E F D H R T : ℝ) :=
  (D*B+A*H)*(34*R)^2 + pairLoss A B E F R T

theorem broad_run {A B E F D H R T : ℝ} (hr : 1 ≤ R) (ht : 16*R ≤ T)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (he : 0 ≤ E) (hf : 0 ≤ F) (hp : 0 ≤ D) (hq : 0 ≤ H)
    {f g : ℤ → ℂ} (h : RunControl f R T A E D) (k : RunControl g R T B F H)
    {c d : ℝ} (hc : |c| ≤ 1/T) (hd : |d| ≤ 1/T) (x : ℝ) :
    ‖broadTest f g x (fun i j => c*((i:ℝ)/2)+d*((j:ℝ)/2)) - 1‖ ≤ broadLoss A B E F D H R T := by
  obtain ⟨bf,f',ef,df⟩ := h
  obtain ⟨bg,g',eg,dg⟩ := k
  let y (i j : ℤ) := c*((i:ℝ)/2)+d*((j:ℝ)/2)
  have hy (i j) : |y i j| ≤ (radius i+radius j)/T := pair_shift (by linarith) hc hd i j
  have r := broad_replace hr ht ha hb hp hq ef.2.1 bg df dg x y hy
    (test_bound hr ht ha hb zero_le_one bf bg (ratio_bound x hy)).1
    (test_bound hr ht ha hb zero_le_one ef.2.1 eg.2.1 (ratio_bound x hy)).1
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add r (pair_control hr ht ha hb he hf ef eg hc hd x))

#print axioms broad_run
end
end LongRunVariance.Symbol.Propagation

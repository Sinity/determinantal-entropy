import LongRunVariance.BroadMoment
import LongRunVariance.Charge

noncomputable section
namespace LongRunVariance.Symbol
open Real

def halfBroad (T : ℝ) (i : ℤ) := smooth ((i:ℝ)/2/T) / Z T
def smallC := smooth 0/(6*upper)

lemma smallC_pos : 0 < smallC := div_pos (smooth_pos _) (mul_pos (by norm_num) upper_pos)

lemma Z_upper {T : ℝ} (ht : 1 ≤ T) : Z T ≤ 6*upper*T := by
  have tp : 0 < T := by linarith
  obtain ⟨a,ha,h⟩ := step_exp tp upper_pos.le (show 0 ≤ 1/(2*T) by positivity)
    (raw_even T) (raw_tail tp)
  have e : (fun i => |raw T i| * exp (0*|step i|)) = raw T := by
    funext i
    rw [zero_mul,exp_zero,mul_one,abs_of_pos (show 0 < raw T i from smooth_pos _)]
  unfold ExpBound at h
  rw [e] at h
  rw [← (raw_sum tp).unique h] at ha
  linarith [le_mul_of_one_le_right upper_pos.le ht]

lemma halfBroad_lower {T : ℝ} (ht : 1 ≤ T) (i : ℤ) :
    smallC/T * exp (-|(i:ℝ)/2|/T) ≤ halfBroad T i := by
  have tp : 0 < T := by linarith
  calc
    _ = exp (-|(i:ℝ)/2/T|)*smooth 0 / (6*upper*T) := by
      rw [abs_div _ T,abs_of_pos tp,neg_div]
      unfold smallC
      ring
    _ ≤ _ := div_le_div₀ (smooth_pos _).le (smooth_bounds _).1 (Z_pos ht) (Z_upper ht)

lemma halfBroad_pos {T : ℝ} (ht : 1 ≤ T) (i : ℤ) : 0 < halfBroad T i :=
  div_pos (smooth_pos _) (Z_pos ht)

lemma halfBroad_sum {T : ℝ} (ht : 1 ≤ T) : Summable (halfBroad T) := by
  have tp : 0 < T := by linarith
  obtain ⟨B,_,h⟩ := slot_bound (show 0 < T/3 by positivity)
  have f : Function.Injective (Sum.inr : ℤ → Slot) := Sum.inr_injective
  apply Summable.of_nonneg_of_le (fun i => (halfBroad_pos ht i).le) _
    ((h.summable.comp_injective f).mul_right (upper / Z T))
  intro i
  apply (div_le_div_of_nonneg_right (smooth_bounds _).2 (Z_pos ht).le).trans_eq
  simp only [Function.comp_apply,residual,Sum.elim_inr,abs_div,abs_of_pos tp,
    abs_of_pos (by norm_num : (0:ℝ) < 2),upper]
  ring_nf

#print axioms halfBroad_sum
#print axioms halfBroad_lower
end LongRunVariance.Symbol

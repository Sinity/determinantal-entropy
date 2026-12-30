import LongRunVariance.SmoothedLog

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory

def analyticLog (R : ℝ) (z : ℂ) := logSmooth R (R*z) 0 0

lemma bell_shift (z : ℂ) (v t : ℝ) :
    bell (z+t) (v+t) = bell z v := by
  rw [bell,bell,Complex.ofReal_add,add_sub_add_right_eq_sub]

theorem log_translate {R : ℝ} (hr : 0 < R) (z : ℂ) (x : ℝ) :
    analyticLog R (x+z) = logSmooth R (R*z) 0 x := by
  unfold analyticLog logSmooth
  rw [← integral_add_right_eq_self (fun v => bell ((R:ℂ)*(x+z)) v * logDraw R 0 0 v) (R*x)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  dsimp only
  rw [mul_add,add_comm ((R:ℂ)*x),← Complex.ofReal_mul,bell_shift,logDraw,logDraw,
    zero_add,add_div,mul_div_cancel_left₀ _ hr.ne',add_comm (v/R)]

lemma logSmooth_period (R : ℝ) (z : ℂ) (n : ℕ) :
    Function.Periodic (logSmooth R z n) (2*π) := by
  intro x
  unfold logSmooth
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  dsimp only
  rw [logDraw,logDraw,add_right_comm,log_period]

theorem analyticLog_period {R : ℝ} (hr : 0 < R) :
    Function.Periodic (analyticLog R) (2*π) := by
  intro z
  rw [add_comm,← show ((2*π:ℝ):ℂ) = 2*π by push_cast; rfl,log_translate hr,
    ← zero_add (2*π:ℝ),logSmooth_period R ((R:ℂ)*z) 0 0]
  rfl

#print axioms log_translate
#print axioms analyticLog_period
end
end LongRunVariance.Symbol.Propagation

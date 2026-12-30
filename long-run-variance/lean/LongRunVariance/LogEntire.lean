import LongRunVariance.LogShift
import LongRunVariance.BellDeriv

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory Set Filter Topology

theorem smooth_entire {R : ℝ} (hr : 0 < R) (z : ℂ) :
    DifferentiableAt ℂ (fun w => logSmooth R w 0 0) z := by
  obtain ⟨C,c⟩ := draw_bound hr (by decide : 0 ≤ 46)
  let M := ‖z‖+1
  have s : {w : ℂ | ‖w‖ < M} ∈ 𝓝 z :=
    isOpen_lt continuous_norm continuous_const |>.mem_nhds (by dsimp [M]; linarith)
  have f : Continuous (fun v => bellD z v * logDraw R 0 0 v) := by
    apply Continuous.mul _ (logDraw_continuous hr (by decide) 0)
    exact (bell_cont z).mul (by fun_prop)
  have b : ∀ᵐ v : ℝ, ∀ w ∈ {w : ℂ | ‖w‖ < M},
      ‖bellD w v * logDraw R 0 0 v‖ ≤ majorantD M v * C := by
    refine Eventually.of_forall fun v w hw => ?_
    have a := bellD_bound (le_of_lt (show ‖w‖ < M from hw)) v
    rw [norm_mul]
    exact mul_le_mul a (c 0 v) (norm_nonneg _) ((norm_nonneg _).trans a)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w v => bell w v * logDraw R 0 0 v)
    (F' := fun w v => bellD w v * logDraw R 0 0 v) s
    (Eventually.of_forall fun w => (draw_integrable hr (by decide : 0 ≤ 46) w 0).aestronglyMeasurable)
    (draw_integrable hr (by decide : 0 ≤ 46) z 0) f.aestronglyMeasurable
    b ((majorantD_int M).mul_const C)
    (Eventually.of_forall fun v w _ => (bell_deriv w v).mul_const (logDraw R 0 0 v))).2.differentiableAt

theorem log_entire {R : ℝ} (hr : 0 < R) : Differentiable ℂ (analyticLog R) :=
  fun z => (smooth_entire hr (R*z)).comp z (((hasDerivAt_id' z).const_mul (R:ℂ)).differentiableAt)

#print axioms log_entire
end
end LongRunVariance.Symbol.Propagation

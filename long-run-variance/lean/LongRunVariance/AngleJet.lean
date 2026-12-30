import LongRunVariance.TargetSupport
import LongRunVariance.TargetDeriv

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Set Filter Topology

def angleJet (m : ℕ) (t : ℝ) := targetJet (1/24) m (angle t)

lemma angleJet_cont (m : ℕ) : Continuous (angleJet m) := by
  unfold angleJet angle
  apply Continuous.comp (targetJet (1/24) m).continuous
  fun_prop

lemma angleJet_deriv {m : ℕ} (hm : m < 46) (t : ℝ) :
    HasDerivAt (angleJet m) ((1/(4*π):ℝ) • angleJet (m+1) t) t := by
  have g : HasDerivAt (fun x : ℝ => x/(4*π)) (1/(4*π)) t := (hasDerivAt_id' t).div_const _
  have d := (target_derivatives (by norm_num : (0:ℝ)<1/24) m hm (t/(4*π))).scomp (h := fun x : ℝ => x/(4*π)) t g
  exact d

lemma angleJet_off {m : ℕ} (hm : m ≤ 46) {t : ℝ} (h : 1 < |t|) (u : |t| < π) :
    angleJet m t = 0 := by
  induction m generalizing t with
  | zero => rw [angleJet,target_start,target_outside u.le h]
  | succ m ih =>
    have e : angleJet m =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually (Ioo_mem_nhds h u)] with x hx
      exact ih (by omega) hx.1 hx.2
    have d := (angleJet_deriv hm t).congr_of_eventuallyEq e.symm
    exact (smul_eq_zero.mp (d.unique (hasDerivAt_const t (0:ℂ)))).resolve_left (by positivity)

#print axioms angleJet_off
end
end LongRunVariance.Symbol.Propagation

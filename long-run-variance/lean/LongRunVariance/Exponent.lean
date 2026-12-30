import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Real Topology
namespace LongRunVariance

theorem exponent {f : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
    (bounds : ∀ᶠ B : ℝ in atTop, 1 / (384 * B ^ 2) ≤ f B ∧
      f B ≤ C * log B ^ 4 / B ^ 2) :
    Tendsto (fun B => log (f B) / log B) atTop (𝓝 (-2)) := by
  have const (c : ℝ) : Tendsto (fun B : ℝ => c / log B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have ratio : Tendsto (fun B : ℝ => log (log B) / log B) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  have low : Tendsto (fun B : ℝ => -log 384 / log B - 2) atTop (𝓝 (-2)) := by
    simpa using (const (-log 384)).sub_const 2
  have up : Tendsto (fun B : ℝ => log C / log B + 4 * (log (log B) / log B) - 2)
      atTop (𝓝 (-2)) := by
    simpa using ((const (log C)).add (ratio.const_mul 4)).sub_const 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low up
  · filter_upwards [bounds,eventually_gt_atTop (1:ℝ)] with B h hB
    have hl := log_pos hB
    have hb : 0 < B := by linarith
    have L := log_le_log (by positivity) h.1
    rw [log_div one_ne_zero (by positivity),log_mul (by norm_num) (by positivity),log_pow,log_one] at L
    norm_num at L
    field_simp
    linarith
  · filter_upwards [bounds,eventually_gt_atTop (1:ℝ)] with B h hB
    have hl := log_pos hB
    have hb : 0 < B := by linarith
    have L := log_le_log (lt_of_lt_of_le (by positivity) h.1) h.2
    rw [log_div (by positivity) (by positivity),log_mul hc.ne' (by positivity),log_pow,log_pow] at L
    norm_num at L
    field_simp
    linarith

#print axioms exponent
end LongRunVariance

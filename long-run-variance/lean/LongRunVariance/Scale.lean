import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open Filter Real Topology
namespace LongRunVariance

/-- Choose the construction index for a budget t. Apply with t=B² and k=4,
or with t equal to the allowed variance and k=3. -/
theorem choose_scale (k N : ℕ) {C : ℝ} (hc : 1 ≤ C) :
    ∀ᶠ t : ℝ in atTop, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      C * n * log n ^ k ≤ t ∧ C / n ≤ 2 * C ^ 2 * log t ^ k / t := by
  have hc' : 0 < C := by linarith
  have H : Tendsto (fun t : ℝ => log t ^ k / t) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (k : ℝ) (s := 1) zero_lt_one).tendsto_div_nhds_zero
  have hsmall := H.eventually (gt_mem_nhds (show (0:ℝ) < 1 / (C * ((N:ℝ)+2)) by positivity))
  filter_upwards [hsmall,eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with t ht ht1 hlog
  have ht0 : 0 < t := by linarith
  have hlog0 : 0 < log t := by linarith
  let r := t / (C * log t ^ k)
  have hr : (N:ℝ)+2 < r := by
    change log t ^ k / t < 1 / (C * ((N:ℝ)+2)) at ht
    unfold r
    rw [lt_div_iff₀ (by positivity)]
    rw [div_lt_div_iff₀ ht0 (by positivity)] at ht
    linarith
  let n := ⌊r⌋₊
  have lo : r < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hn : (N:ℝ)+1 ≤ n := by linarith
  have hn1 : (1:ℝ) ≤ n := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  have upper : (n:ℝ) ≤ r := Nat.floor_le (by unfold r; positivity)
  have hp : 1 ≤ C * log t ^ k := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hlog)
  have hnt : (n:ℝ) ≤ t := upper.trans (div_le_self ht0.le hp)
  refine ⟨n,by exact_mod_cast (show (N:ℝ) ≤ n by linarith),by exact_mod_cast hn1,?_,?_⟩
  · have hL := log_le_log hn0 hnt
    have hu := (le_div_iff₀ (by positivity : 0 < C * log t ^ k)).mp upper
    calc
      _ ≤ C * n * log t ^ k := by gcongr
      _ ≤ t := by linarith
  · have h2 : r ≤ 2 * n := by linarith
    have hb := (div_le_iff₀ (by positivity : 0 < C * log t ^ k)).mp h2
    rw [div_le_div_iff₀ hn0 ht0]
    linarith only [mul_le_mul_of_nonneg_left hb hc'.le]

#print axioms choose_scale
end LongRunVariance

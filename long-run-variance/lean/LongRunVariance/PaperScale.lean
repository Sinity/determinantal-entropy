import LongRunVariance.MixedPath
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace LongRunVariance.Symbol
open Real Filter Topology

def broadScale (K : ℝ) (n : ℕ) := K*log n^2
def edgeScale (K : ℝ) (n : ℕ) := √(n:ℝ)*broadScale K n

theorem scales {C K : ℝ} (hc : 1 ≤ C) (hk : 1 ≤ K) (hkc : K^2 ≤ C) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ (n:ℝ) ∧ 1 ≤ log n ∧
      1 ≤ edgeScale K n ∧ edgeScale K n ^ 2 ≤ C*n*log n^4 ∧
      1 ≤ broadScale K n ∧ log n*broadScale K n ≤ edgeScale K n ∧
      144*C*(1+2*broadScale K n) ≤ n := by
  have sm : Tendsto (fun t : ℝ => log t ^ 2 / t) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop ((2:ℕ) : ℝ) (s := 1) zero_lt_one).tendsto_div_nhds_zero
  have cp : 0 < C := by linarith
  have kp : 0 < K := by linarith
  have small := (sm.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/(432*C*K) by positivity))
  filter_upwards [small,eventually_ge_atTop (1:ℕ),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with n hs hn hl
  change 1 ≤ log n at hl
  have nt : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  change log n^2/(n:ℝ) < 1/(432*C*K) at hs
  rw [div_lt_div_iff₀ np (by positivity)] at hs
  have t : 1 ≤ broadScale K n := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ hl)
  have st : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr nt
  have b : 432*C*broadScale K n ≤ n := by unfold broadScale; linarith
  refine ⟨nt,hl,one_le_mul_of_one_le_of_one_le st t,?_,t,?_,?_⟩
  · rw [edgeScale,mul_pow,Real.sq_sqrt np.le,broadScale,mul_pow,← pow_mul,show (2:ℕ)*2=4 by decide]
    have g := mul_le_mul_of_nonneg_right hkc (by positivity : 0 ≤ (n:ℝ)*log n^4)
    linarith
  · apply mul_le_mul_of_nonneg_right _ (show 0 ≤ broadScale K n by linarith)
    apply Real.le_sqrt_of_sq_le
    have le : 1 ≤ 432*C*K := one_le_mul_of_one_le_of_one_le (by linarith) hk
    nlinarith [mul_le_mul_of_nonneg_left le (sq_nonneg (log n))]
  · nlinarith [mul_le_mul_of_nonneg_left t cp.le]

#print axioms scales
end LongRunVariance.Symbol

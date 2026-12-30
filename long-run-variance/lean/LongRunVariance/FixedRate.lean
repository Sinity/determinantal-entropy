import LongRunVariance.PaperScale

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Filter Topology

lemma seventh_small :
    ∀ᶠ n : ℕ in atTop, log n ^ 7 ≤ √(n:ℝ) := by
  have sm : Tendsto (fun t : ℝ => log t ^ 14 / t) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop ((14:ℕ) : ℝ) (s := 1) zero_lt_one).tendsto_div_nhds_zero
  have small := (sm.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [small,eventually_ge_atTop (1:ℕ)] with n h hn
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  change log n^14/(n:ℝ) < 1 at h
  rw [div_lt_one p] at h
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul]
  exact h.le

lemma fixed_rate (B : ℝ) :
    ∀ᶠ t : ℕ in atTop, let N := log t; let R := 100*N; let L := √(t:ℝ)*(100000*R*N);
                      62208*exp (B/t)^t*t*N*R^4/L^3 ≤ (62208000*exp B)/R^8 := by
  filter_upwards [seventh_small,eventually_ge_atTop (1:ℕ),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with t sm ht hl
  change 1 ≤ log t at hl
  have p : 0 < (t:ℝ) := by exact_mod_cast ht
  have lp : 0 < log t := by linarith
  have sq := Real.sq_sqrt p.le
  dsimp only
  rw [← exp_natCast_mul,show (t:ℝ)*(B/t) = B by field_simp]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left sm p.le,
    congrArg (fun x => √(t:ℝ)*x) sq, mul_nonneg p.le (Real.sqrt_nonneg (t:ℝ))]

#print axioms fixed_rate
end
end LongRunVariance.Symbol.Propagation

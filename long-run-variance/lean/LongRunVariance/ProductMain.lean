import LongRunVariance.SymbolConditions

noncomputable section
namespace LongRunVariance.Symbol
open Real Filter Propagation

theorem of_products {K : ℝ} (k : 0 ≤ K)
    (g : ∀ᶠ n : ℕ in atTop, ProductGoal n (100*log n) K) : MainStatement := by
  obtain ⟨D,d,strip⟩ := symbol_strip
  obtain ⟨J,j,localBound⟩ := symbol_local
  have p := (target_positive (by norm_num : (0:ℝ)<1/24)).1
  apply of_signed_steps (show 0 ≤ max (2*J) (exp D) from (exp_pos D).le.trans (le_max_right _ _))
    (show 0 ≤ productCost K from add_nonneg k
      (div_nonneg (pow_nonneg k _) (pow_nonneg p.le _))) d j
  filter_upwards [g,lattice_eventual,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (max 1 J)),(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)] with n prod rate hn hlog
  change max 1 J ≤ (n:ℝ) at hn
  change 1 ≤ log n at hlog
  intro even
  let R := 100*log n
  have r : 1 ≤ R := by unfold R; linarith
  have h : SymbolScale n R := ⟨(max_le_iff.mp hn).1,r,rate⟩
  have bound : LineBound n R (exp (D/n)) := ⟨h,(exp_pos _).le,strip n R h⟩
  have t : R ≤ 100000*R*log n := by
    have a := le_mul_of_one_le_right h.rpos.le hlog
    nlinarith
  exact ⟨_,step_conditions d t bound (localBound n R h (max_le_iff.mp hn).2) prod even⟩

#print axioms of_products
end LongRunVariance.Symbol

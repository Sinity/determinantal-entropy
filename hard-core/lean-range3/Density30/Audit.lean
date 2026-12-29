import Density30.Statement

/-! Axioms of the main declarations, and checks of the definitions at simple cases. -/

open MeasureTheory Density30

#print axioms hard_core_density_bounds
#print axioms Density30.main
#print axioms Density30.isGreatest_M
#print axioms Density30.densities_eq_Icc
#print axioms Density30.M_two
#print axioms Density30.M_three_lt
#print axioms Density30.le_M_three
#print axioms Density30.Three.not_masks
#print axioms Density30.Lower3.entry_nonneg

/-- At range zero all sites are independent, so there are no marks at all. -/
theorem Density30.M_zero : M 0 = 0 := by
  obtain ⟨Ω, _, X, μ, h, hd⟩ := (isGreatest_M.{0} 0).1
  have := h.probability
  have u : Renewal.mom X μ ({0} ∪ {1}) = Renewal.mom X μ {0} * Renewal.mom X μ {1} :=
    h.mom_union (by simp)
  have a : Renewal.mom X μ ({0} ∪ {1}) = 0 := h.mom_adjacent (i := 0) (by simp) (by simp)
  have t : Renewal.mom X μ {1} = Renewal.mom X μ {0} := by
    have := h.mom_translate 1 {0}
    rwa [show Renewal.translate 1 {0} = {1} by decide] at this
  rw [a, t, mom_zero, hd] at u
  exact mul_self_eq_zero.mp u.symm

/-- Dependence at a larger range allows at least the same densities. -/
theorem Density30.M_mono {j k : ℕ} (hjk : j ≤ k) : M j ≤ M k := by
  obtain ⟨Ω, m, X, μ, h, hd⟩ := (isGreatest_M.{0} j).1
  refine (isGreatest_M.{0} k).2 ⟨Ω, m, X, μ, ⟨h.1, h.2, h.3, h.4, fun S T d => ?_⟩, hd⟩
  exact h.independent S T fun s hs t ht => lt_of_le_of_lt (by exact_mod_cast hjk) (d s hs t ht)

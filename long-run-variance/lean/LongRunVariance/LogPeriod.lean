import LongRunVariance.ThickBase

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Function Set

lemma log_period (ε : ℝ) (n : ℕ) : Periodic (iteratedDeriv n (logBase ε)) (2*π) := by
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    intro x
    simp only [logBase,thick,baseValue,angleJet_period (m := 0) (by decide) x]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    intro x
    have e : (fun y => iteratedDeriv n (logBase ε) (y+2*π)) =
        iteratedDeriv n (logBase ε) := funext ih
    rw [← deriv_comp_add_const,e]

lemma log_cont {ε : ℝ} (h : 0 < ε) {n : ℕ} (hn : n ≤ 46) :
    Continuous (iteratedDeriv n (logBase ε)) :=
  ((contDiff_nat_iff_iteratedDeriv (n := 46)).mp (logBase_smooth h)).1 n hn

lemma log_uniform {ε : ℝ} (h : 0 < ε) {n : ℕ} (hn : n ≤ 46) :
    ∃ C : ℝ, ∀ x : ℝ, ‖iteratedDeriv n (logBase ε) x‖ ≤ C := by
  obtain ⟨C,c⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn
    (log_cont h hn).continuousOn
  refine ⟨C,fun x => ?_⟩
  obtain ⟨k,g,_⟩ := existsUnique_sub_zsmul_mem_Ioc (by positivity : 0 < 2*π) x (-π)
  rw [← (log_period ε n).sub_zsmul_eq k (x := x)]
  exact c _ ⟨g.1.le,by linarith [g.2]⟩

#print axioms log_uniform
end
end LongRunVariance.Symbol.Propagation

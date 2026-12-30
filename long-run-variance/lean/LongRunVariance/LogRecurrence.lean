import LongRunVariance.ThickBase

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset

lemma log_eq {ε : ℝ} (h : 0 < ε) : deriv (logBase ε) * thick ε = deriv (thick ε) := by
  ext x
  have p := (thick_pos h x).ne'
  have d := ((thick_smooth ε).differentiable (by norm_num) x).hasDerivAt.log p
  rw [Pi.mul_apply,show deriv (logBase ε) x = _ from d.deriv,div_mul_cancel₀ _ p]

theorem log_recurrence {ε : ℝ} (h : 0 < ε) {n : ℕ} (hn : n < 46) (x : ℝ) :
    iteratedDeriv (n+1) (logBase ε) x * thick ε x =
      iteratedDeriv (n+1) (thick ε) x -
      ∑ i ∈ range n, (n.choose i : ℝ) * iteratedDeriv (i+1) (logBase ε) x *
        iteratedDeriv (n-i) (thick ε) x := by
  have f : ContDiff ℝ (n : WithTop ENat) (deriv (logBase ε)) := by
    apply ContDiff.deriv'
    apply (logBase_smooth h).of_le
    exact_mod_cast (show n+1 ≤ 46 from hn)
  have g : ContDiff ℝ (n : WithTop ENat) (thick ε) :=
    (thick_smooth ε).of_le (by exact_mod_cast hn.le)
  have e := iteratedDeriv_mul (n := n) (f.contDiffAt (x := x)) g.contDiffAt
  rw [log_eq h,sum_range_succ,Nat.choose_self,Nat.sub_self,iteratedDeriv_zero,
    Nat.cast_one,one_mul] at e
  simp_rw [iteratedDeriv_succ']
  exact eq_sub_of_add_eq' e.symm

#print axioms log_recurrence
end
end LongRunVariance.Symbol.Propagation

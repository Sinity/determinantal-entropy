import LongRunVariance.Walk

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Finset

theorem propagate_eq {m : ℕ} (ls : Fin m → Layer) (j : ℤ) :
    propagate (pointMass 0) (List.ofFn ls) j = ∑' v, toEnd ls j v := by
  induction m generalizing j with
  | zero =>
    simp [propagate,toEnd,walk,pointMass,eq_comm]
  | succ m ih =>
    let e : (ℤ × (Fin m → ℤ)) ≃ (Fin (m+1) → ℤ) :=
      Fin.snocEquiv (fun _ => ℤ)
    have s : Summable (fun p => toEnd ls j (e p)) := (endpoint_sum ls j).comp_injective e.injective
    rw [← e.tsum_eq (toEnd ls j),s.tsum_prod,List.ofFn_succ',List.concat_eq_append,
      prop_append,propagate,propagate,Layer.step,convolve,← tsum_mul_left]
    apply tsum_congr
    intro i
    rw [ih,← mul_assoc,← tsum_mul_left]
    apply tsum_congr
    intro v
    exact (walk_snoc ls v i j).symm

#print axioms propagate_eq
end
end LongRunVariance.Symbol.Propagation

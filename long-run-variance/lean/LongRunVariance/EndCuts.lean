import LongRunVariance.CutPartition
import LongRunVariance.EmptyWalk

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
open scoped Classical
variable {τ R N L C : ℝ} {z : ℕ → Option ℝ} {m : ℕ} {u : ℤ} {A : ℤ → ℝ}

def totalDelta {a : ℤ → ℕ → ℝ} (p : Cuts τ a m u) := (p.val.map Piece.delta).sum

theorem end_cuts (hr : 0 < R) (hn : 0 ≤ N) (hc : 0 ≤ C) (ht : 0 < τ)
    (ha : Summable A) (strip : Strip (onOdd A) R C)
    (b : ∀ p : Cuts τ (scoreAtLevel N L z) m u,
      ∀ q ∈ p.val, PieceControlled R (scoreAtLevel N L z) q) (d : ℤ) :
    HasSum (fun p => if totalDelta p = d then cutValue A (b p) else 0)
      (∑' v : Fin m → ℤ, if displacement (oddSteps v) = d then walkWeight A N L z u v else 0) := by
  let w := walkWeight (m := m) A N L z u
  let f (v : Fin m → ℤ) := if displacement (oddSteps v) = d then w v else 0
  let out := chooseCuts (m := m) ht (scoreAtLevel N L z) u
  have sm : Summable f := by
    apply Summable.of_norm_bounded (walk_weight_sum ha hn L z u m).norm
    intro v
    unfold f w
    split <;> simp
  refine (sm.hasSum.tsum_fiberwise out).congr_fun ?_
  intro p
  rw [← cut_fiber_mass hr hn hc ht strip p (b p)]
  change (if totalDelta p = d then ∑' v : out ⁻¹' {p}, w v.val else 0) = ∑' v : out ⁻¹' {p}, f v.val
  have e (v : out ⁻¹' {p}) : displacement (oddSteps v.val) = totalDelta p := by
    have q : out v.val = p := v.property
    exact (choose_delta ht _ _ v.val).symm.trans (congrArg totalDelta q)
  simp only [f,e]
  split <;> simp_all only [ite_true,ite_false,tsum_zero]

#print axioms end_cuts
end
end LongRunVariance.Symbol.Propagation

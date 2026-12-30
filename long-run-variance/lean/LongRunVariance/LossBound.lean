import LongRunVariance.EmptyBound

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
variable {n : ℕ} {R N L T D η : ℝ} {s : Fin (n+1) → ℤ} {A : ℤ → ℝ}

def lossBase : LossIndex R N L s → ℝ
  | .inl i => recordBase i.2 i.1.val.1.property
  | .inr p => emptyBase p

def lossRise : LossIndex R N L s → Fin (n+1) → ℤ
  | .inl i => shifted i.2
  | .inr _ => fun _ => 0

theorem loss_bound (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (hd : 0 ≤ D) (strip : Strip (onOdd A) R (exp D)) (ht : 1 ≤ T)
    (fam : FamilyBound (n+1) T L hr hn strip) (he : 0 < η) (hu : η < 1)
    (x : LossIndex R N L s) :
    |lossValue hr hn hl le strip ht η s x| ≤
      broadProduct η T (lossCode hr x).src.1 (lossRise x) *
        exp (lossBase x + ((n+1:ℝ)*D+1/2) - groupTravel (lossCode hr x)/(2*R)) := by
  cases x with
  | inl i =>
    have e : groupTravel (lossCode hr (Sum.inl i)) = recordTravel i.2 := group_travel hr i
    rw [e]
    exact record_bound hr hn hl le hd strip ht fam he hu i.1.val.1.property i.2
  | inr p => exact empty_bound hr hn hl le strip hu T p

#print axioms loss_bound
end
end LongRunVariance.Symbol.Propagation

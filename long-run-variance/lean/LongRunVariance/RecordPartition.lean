import LongRunVariance.RawRecord

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ}
variable {R N L T C : ℝ} {A : ℤ → ℝ}

abbrev SlotClass (R N L : ℝ) (s : Fin (n+1) → ℤ) (r : Levels J) (j : JumpSlot J) :=
  SideClass R N L (beforeLevel J s r j.val) (leftData s j) ×
  SideClass R N L (plateau J s r j.val) (rightData s j)

abbrev Grouping (R N L : ℝ) (s : Fin (n+1) → ℤ) (r : Levels J) :=
  ∀ j : JumpSlot J, SlotClass R N L s r j

def recordValue (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (strip : Strip (onOdd A) R C) (ht : 1 ≤ T) (η : ℝ) (h : (jumps J).Nonempty)
    (s : Fin (n+1) → ℤ) (r : Levels J) (p : Grouping R N L s r) :=
  rawScale η T N L s h r * ∏ j : JumpSlot J,
    pairValue hr hn hl le strip ht (rise J s r j.val) (p j)

theorem record_partition (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (hc : 0 ≤ C) (ha : Summable A) (strip : Strip (onOdd A) R C) (ht : 1 ≤ T)
    (sa : ∀ i, A (-i-1) = A i) (η : ℝ) (h : (jumps J).Nonempty)
    (s : Fin (n+1) → ℤ) (r : Levels J) :
    HasSum (recordValue hr hn hl le strip ht η h s r)
      (actualWeight η A (broad T) (rawEdge N L) s ⟨⟨J,h⟩,r⟩) := by
  rw [raw_record ht hn ha h sa]
  exact (slot_sum (SlotClass R N L s r)
    (fun j => pairValue hr hn hl le strip ht (rise J s r j.val))
    (fun j => ∑' p, rawPair A T N L s r j p)
    (fun j => pair_partition hr hn hl le hc ha strip ht (rise J s r j.val)
      (beforeLevel J s r j.val) (plateau J s r j.val) (leftData s j) (rightData s j))).mul_left _

#print axioms record_partition
end
end LongRunVariance.Symbol.Propagation

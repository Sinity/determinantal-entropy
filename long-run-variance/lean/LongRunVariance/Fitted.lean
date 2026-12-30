import LongRunVariance.AssignedMotion
import LongRunVariance.AssignedGain
import LongRunVariance.EmptyGeometry

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {R N L T : ℝ} {s : Fin (n+1) → ℤ}

def Fitted (hr : 0 < R) (N L T : ℝ) (s : Fin (n+1) → ℤ) :=
  ∀ i : GroupIndex R N L s, ∃ a : Assignment (groupCode hr i), Fits T i.2 a.label

theorem geometry_of_fit (hr : 0 < R) (hn : 0 ≤ N) (ht : 1 ≤ T)
    (hs : T*(1/(100*R)) = 1000*N) (hu : 1/(100*R) ≤ N)
    (hl : L^2 = (n+1:ℝ)*T^2) (f : Fitted hr N L T s) : Geometry hr T s N L := by
  rintro (i|p)
  · obtain ⟨a,fit⟩ := f i
    have pres : Preserves ⟨i.1.val.1.val,i.1.val.2⟩ a.label :=
      insert_preserves _ _ a.nonempty _
    refine ⟨a,?_,assigned_gain hr hn ht hs hu hl i.1.val.1.property i.2 _ pres fit⟩
    have e : groupTravel (lossCode hr (Sum.inl i)) = recordTravel i.2 := group_travel hr i
    rw [e]
    exact assigned_motion hr hn ht hs hu i.1.val.1.property i.2 _ pres fit
  · exact ⟨emptyAssign hr T p,empty_geometry hr hn ht hs hu hl p⟩

#print axioms geometry_of_fit
end
end LongRunVariance.Symbol.Propagation

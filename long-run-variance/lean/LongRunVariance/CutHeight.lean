import LongRunVariance.CutFiber
import LongRunVariance.CutSegment

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {τ : ℝ} {a : ℤ → ℕ → ℝ} {m : ℕ} {u : ℤ} {ps : List Piece}

lemma running_odd (v : Fin m → ℤ) (i : Fin m) :
    (∑ k ∈ range (i.val+1), increments v k) = partialSums (oddSteps v) i := by
  symm
  unfold partialSums
  apply sum_bij (fun j _ => j.val)
  · intro j h
    exact mem_range.mpr (Nat.lt_succ.mpr (show j ≤ i from mem_Iic.mp h))
  · intro j _ k _ e
    exact Fin.ext e
  · intro j hj
    have e := mem_range.mp hj
    exact ⟨⟨j,by omega⟩,mem_Iic.mpr (show j ≤ i.val by omega),rfl⟩
  · intro j _
    simp [increments,oddSteps]

theorem cut_height (h : Traversal τ a 0 m u ps) (v : Fin m → ℤ)
    (f : ∀ p ∈ ps, follows (pathAt u v) p) (i : Fin ps.length) (j : Fin (ps.get i).len) :
    (pathAt u v ((cutSlot h ⟨i,j⟩).val+1):ℝ)/2 =
      ((ps.get i).level:ℝ)/2+heightDelta (cutRead h v i) j := by
  have e : pathAt u v ((cutSlot h ⟨i,j⟩).val+1) =
      (ps.get i).level + partialSums (oddSteps (cutRead h v i)) j := by
    rw [(f _ (List.get_mem ps i)).1,← running_odd,pathAt,pathAt]
    change u+(∑ k ∈ range ((ps.get i).start+j.val+1), increments v k) = _
    rw [Nat.add_assoc,sum_range_add,← add_assoc]
    refine congrArg (fun z => u+(∑ k ∈ range (ps.get i).start, increments v k)+z) ?_
    apply sum_congr rfl
    intro k hk
    have p := mem_range.mp hk
    have a : k < (ps.get i).len := by omega
    rw [read_increment h v i ⟨k,a⟩]
    simp only [increments,dif_pos a]
  rw [e,Int.cast_add,add_div,odd_prefix]

#print axioms cut_height
end
end LongRunVariance.Symbol.Propagation

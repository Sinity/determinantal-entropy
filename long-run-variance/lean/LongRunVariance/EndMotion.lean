import LongRunVariance.RunMotion
import LongRunVariance.LossCode
import LongRunVariance.CompareJumps

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {s : Fin (n+1) → ℤ}

lemma along_before (y : Label n) (w : ℕ → ℝ) (zero : w 0 = 0)
    (matchAt : ∀ i : Fin n, (plateau y.1.val s y.2 i.castSucc:ℝ)/2 = w (i.val+1))
    (i : Fin (n+1)) : (beforeLevel y.1.val s y.2 i:ℝ)/2 = w i.val := by
  by_cases a : i.val = 0
  · have e : ¬ ((jumps y.1.val).filter (· < i)).Nonempty := by
      rintro ⟨j,h⟩
      have g := (mem_filter.mp h).2
      change j.val < i.val at g
      omega
    simp [beforeLevel,e,a,zero]
  rw [before_prev _ _ _ i (by omega)]
  let j : Fin n := ⟨i.val-1,by omega⟩
  have b : prevSlot i = j.castSucc := Fin.ext rfl
  rw [b,matchAt,show j.val+1=i.val by dsimp [j]; omega]

lemma empty_change (y : Label n) (s : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    changeLength (emptySource n) y (fun _ => 0) (rise y.1.val s y.2) i =
      |(plateau y.1.val s y.2 i:ℝ)/2-(beforeLevel y.1.val s y.2 i:ℝ)/2| := by
  have e : changeLength (emptySource n) y (fun _ => 0) (rise y.1.val s y.2) i =
      halfDistance (rise y.1.val s y.2 i) := by
    by_cases h : y.1.val i = true
    · simp [changeLength,emptySource,h]
    · have a : i ∉ jumps y.1.val := by simp [jumps,h]
      simp [changeLength,emptySource,h,rise_free _ _ _ a,halfDistance]
  rw [e,halfDistance,rise,Int.cast_sub,sub_div]

theorem end_motion (y : Label n) (w : ℕ → ℝ) (zero : w 0 = 0)
    (matchAt : ∀ i : Fin n, (plateau y.1.val s y.2 i.castSucc:ℝ)/2 = w (i.val+1))
    (last : Fin.last n ∈ jumps y.1.val) :
    (∑ i, changeLength (emptySource n) y (fun _ => 0) (rise y.1.val s y.2) i) ≤
      motion w 0 (n+1) + |w (n+1)-(ending s:ℝ)/2| := by
  have h : ¬ later y.1.val (Fin.last n) := by
    rintro ⟨j,_,hj⟩
    exact (not_lt_of_ge (Fin.le_last j)) hj
  have e : plateau y.1.val s y.2 (Fin.last n) = ending s := by
    rw [plateau_jump _ _ _ last]
    simp [levelAt,h,ending]
  simp_rw [empty_change,along_before y w zero matchAt]
  rw [Fin.sum_univ_castSucc,e,motion,sum_range_succ,← Fin.sum_univ_eq_sum_range]
  simp only [matchAt,Fin.val_castSucc,Fin.val_last,zero_add,add_assoc]
  apply add_le_add le_rfl
  have g := abs_sub_le ((ending s:ℝ)/2) (w (n+1)) (w n)
  rw [abs_sub_comm ((ending s:ℝ)/2) (w (n+1))] at g
  linarith

#print axioms end_motion
end
end LongRunVariance.Symbol.Propagation

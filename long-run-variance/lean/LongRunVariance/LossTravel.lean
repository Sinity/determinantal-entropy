import LongRunVariance.LossCode
import LongRunVariance.RecordBound

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {R N L : ℝ} {s : Fin (n+1) → ℤ}

lemma travel_code (hr : 0 < R) {J : Mask n} {r : Levels J} (p : Grouping R N L s r) :
    SideClass.distance (recordCode hr p) = recordTravel p := by
  have g (js : List (JumpSlot J)) :
      SideClass.distance (js.flatMap (slotCode hr p)) = (js.map (slotTravel p)).sum := by
    induction js with
    | nil => simp [SideClass.distance,allDeltas,displacements]
    | cons j js ih =>
      rw [List.flatMap_cons,SideClass.distance_append,ih,List.map_cons,List.sum_cons,
        slotCode,SideClass.distance_append,SideClass.distance_code,SideClass.distance_code,slotTravel]
  let e := ((jumps J).orderIsoOfFin rfl).toEquiv
  rw [recordCode,g,slotList,List.map_ofFn,List.sum_ofFn,recordTravel,← e.sum_comp]
  rfl

theorem group_travel (hr : 0 < R) (i : GroupIndex R N L s) :
    groupTravel (groupCode hr i) = recordTravel i.2 :=
  travel_code hr i.2

lemma empty_travel (hr : 0 < R) (p : EmptyIndex R N L s) :
    groupTravel (emptyCode hr p) =
      ∑ i, |((p.val.val.get i).delta:ℝ)|/2 := by
  rw [SideClass.sum_get p.val.val (fun q => |(q.delta:ℝ)|/2)]
  simp [groupTravel,emptyCode,allDeltas,displacements,Function.comp_def]

#print axioms group_travel
#print axioms empty_travel
end
end LongRunVariance.Symbol.Propagation

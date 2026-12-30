import LongRunVariance.SideCode
import LongRunVariance.RecordPartition

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}
variable {R N L : ℝ}

def slotCode (hr : 0 < R) (p : Grouping R N L s r) (j : JumpSlot J) :=
  (p j).1.code hr ++ (p j).2.code hr

def slotSelection (R N L : ℝ) (s : Fin (n+1) → ℤ) (r : Levels J) (j : JumpSlot J) :=
  sideSelection R N L (beforeLevel J s r j.val) (leftData s j) ++
  sideSelection R N L (plateau J s r j.val) (rightData s j)

def slotList (J : Mask n) := List.ofFn ((jumps J).orderIsoOfFin rfl)

lemma slot_mem (j : JumpSlot J) : j ∈ slotList J := by
  exact List.mem_ofFn.mpr (((jumps J).orderIsoOfFin rfl).surjective j)

def recordCode (hr : 0 < R) (p : Grouping R N L s r) :=
  (slotList J).flatMap (slotCode hr p)

theorem record_select (hr : 0 < R) (p : Grouping R N L s r) :
    (recordCode hr p).map CutRun.run = (slotList J).flatMap (slotSelection R N L s r) := by
  simp [recordCode,slotCode,List.map_flatMap,SideClass.selected]
  rfl

theorem record_inj (hr : 0 < R) :
    Function.Injective (recordCode (s := s) (r := r) (N := N) (L := L) hr) := by
  intro p q eq
  have g (js : List (JumpSlot J)) (e : js.flatMap (slotCode hr p) = js.flatMap (slotCode hr q)) :
      ∀ j ∈ js, p j = q j := by
    induction js with
    | nil => simp
    | cons j js ih =>
      simp only [List.flatMap_cons,slotCode,List.append_assoc] at e
      obtain ⟨a,b⟩ := SideClass.consume hr (p j).1 (q j).1 e
      obtain ⟨c,d⟩ := SideClass.consume hr (p j).2 (q j).2 b
      intro i hi
      rcases List.mem_cons.mp hi with rfl | m
      · exact Prod.ext a c
      · exact ih d i m
  exact funext fun j => g _ eq j (slot_mem j)

theorem record_nonempty (hr : 0 < R) (p : Grouping R N L s r)
    (bad : ¬ GoodLevels R N L s r) : recordCode hr p ≠ [] := by
  intro e
  apply bad
  intro j
  have a : slotCode hr p j = [] := by
    by_contra g
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ g
    have q : x ∈ recordCode hr p := List.mem_flatMap.mpr ⟨j,slot_mem j,hx⟩
    simp [e] at q
  exact ⟨((p j).1.empty_iff hr).mp (List.append_eq_nil_iff.mp a).1,
    ((p j).2.empty_iff hr).mp (List.append_eq_nil_iff.mp a).2⟩

#print axioms record_inj
#print axioms record_nonempty
end
end LongRunVariance.Symbol.Propagation

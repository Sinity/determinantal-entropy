import LongRunVariance.Price
import LongRunVariance.Recover

noncomputable section
namespace LongRunVariance.Symbol
open Finset

def padded {α : Type} (m : ℕ) (xs : List α) (marker : α) (h : xs.length ≤ m) : Fin m → α :=
  let v := xs ++ List.replicate (m-xs.length) marker
  fun i => v.get ⟨i.val,by simp only [v,List.length_append,List.length_replicate]; omega⟩

lemma padded_list {α : Type} {m : ℕ} (xs : List α) (marker : α) (h : xs.length ≤ m) :
    List.ofFn (padded m xs marker h) = xs ++ List.replicate (m-xs.length) marker := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    simp [padded]

variable {n m : ℕ}

def places (xs : List (Fin (n+1))) (h : xs.length ≤ m) : Fin m → Fin ((n+1)+1) :=
  padded m (xs.map Fin.castSucc) (Fin.last _) (by simpa)

lemma place_marked (xs : List (Fin (n+1))) (h : xs.length ≤ m) (i : Fin (n+1)) :
    markers (places xs h) i ↔ i ∈ xs := by
  have ne : i.castSucc ≠ Fin.last (n+1) := (Fin.castSucc_lt_last i).ne
  change (∃ j, places xs h j = i.castSucc) ↔ _
  rw [← List.mem_ofFn]
  unfold places
  rw [padded_list]
  simp [ne,Ne.symm ne]

def deltas (xs : List ℤ) (h : xs.length ≤ m) : Fin m → Slot :=
  padded m (xs.map Sum.inr) (.inl ()) (by simpa)

def readSlot : Slot → Option ℤ := Sum.elim (fun _ => none) some

lemma read_deltas (xs : List ℤ) (h : xs.length ≤ m) :
    (List.ofFn (deltas xs h)).filterMap readSlot = xs := by
  rw [deltas,padded_list,List.filterMap_append]
  have zeros (k : ℕ) : (List.replicate k (.inl () : Slot)).filterMap readSlot = [] := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,readSlot] at ih ⊢
  rw [zeros,List.append_nil]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.filterMap_cons]
    exact congrArg (List.cons a) (ih (by simp at h; omega))

lemma sum_deltas (xs : List ℤ) (h : xs.length ≤ m) :
    ∑ i, distanceSlot (deltas xs h i) = (xs.map fun d : ℤ => |(d:ℝ)|/2).sum := by
  rw [← List.sum_ofFn,← Function.comp_def,← List.map_ofFn,deltas,padded_list]
  simp [List.map_map,Function.comp_def,distanceSlot]

#print axioms place_marked
#print axioms read_deltas
#print axioms sum_deltas
end LongRunVariance.Symbol

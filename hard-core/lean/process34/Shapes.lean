import Kernel

namespace Finite28

/-- All closed nonsingleton components are stored in nondecreasing order.
A last occupied site must belong to a nonempty pending run. -/
structure ScanOK (s : State) : Prop where
  live : s.last = true → 0 < s.run
  sorted : s.closed.Pairwise (· ≤ ·)
  sizes : ∀ j ∈ s.closed, 2 ≤ j

/-- Closing a run inserts exactly one copy, even if its size already occurs. -/
theorem finish_counts (s : State) (j : Nat) :
    (finish s).singles = s.singles + (if s.run = 1 then 1 else 0) ∧
    (finish s).closed.count j =
      s.closed.count j + (if 2 ≤ j ∧ s.run = j then 1 else 0) := by
  match e : s.run with
  | 0 => simp [finish, e]; omega
  | 1 => simp [finish, e]; omega
  | k+2 =>
    have c := (List.mergeSort_perm ((k+2) :: s.closed) (fun a b => decide (a ≤ b))).count_eq j
    simp [finish, e, c, List.count_cons]
    split <;> split <;> omega

private theorem sorted_merge (t : Shape) : t.mergeSort.Pairwise (· ≤ ·) := by
  simpa using List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by simp; omega) (by simp; omega) t

theorem ScanOK.closed_ok {s : State} (hs : ScanOK s) :
    ScanOK (finish s) ∧ (finish s).run = 0 ∧ (finish s).last = false := by
  match e : s.run with
  | 0 =>
    have l : s.last = false := by
      apply Bool.eq_false_iff.mpr
      intro t
      have := hs.live t
      omega
    simp [finish, e, l, hs]
  | 1 =>
    simp only [finish, e, and_true]
    exact ⟨by simp, hs.sorted, hs.sizes⟩
  | k+2 =>
    simp only [finish, e, and_true]
    refine ⟨by simp, sorted_merge _, ?_⟩
    intro j hj
    rcases List.mem_cons.mp (List.mem_mergeSort.mp hj) with rfl | m
    · omega
    · exact hs.sizes j m

def ready : Option State → Prop
  | none => True
  | some s => ScanOK s

theorem ready_advance {o : Option State} (ho : ready o) (b : Bool) :
    ready (advance o b) := by
  cases o with
  | none => trivial
  | some s =>
    change ScanOK s at ho
    cases b <;> cases e : s.last <;> simp only [advance, skip, e, Bool.false_eq_true,
      ite_true, ite_false, ready]
    · exact ho.closed_ok.1
    · exact ⟨by simp, ho.sorted, ho.sizes⟩
    · exact ⟨by simp [takeSite], ho.sorted, ho.sizes⟩

theorem ready_read (v : List Bool) : ready (readPrefix v) := by
  suffices ∀ o, ready o → ready (v.foldl advance o) from
    this (some {}) (show ScanOK {} from ⟨by simp, by simp, by simp⟩)
  induction v with
  | nil => exact fun _ ho => ho
  | cons b v ih => exact fun _ ho => ih _ (ready_advance ho b)

theorem finished_shape {v : List Bool} {s : State} (hv : readPrefix v = some s) :
    (finish s).closed.Pairwise (· ≤ ·) ∧ ∀ j ∈ (finish s).closed, 2 ≤ j := by
  have hs : ready (some s) := by rw [← hv]; exact ready_read v
  change ScanOK s at hs
  exact ⟨hs.closed_ok.1.sorted, hs.closed_ok.1.sizes⟩

#print axioms finish_counts
#print axioms finished_shape
end Finite28

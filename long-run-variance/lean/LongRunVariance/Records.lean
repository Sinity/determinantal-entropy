import LongRunVariance.ExpandPath

noncomputable section
namespace LongRunVariance.Symbol
open Finset
variable {n : ℕ}

abbrev Mask (n : ℕ) := Fin (n+1) → Bool
def jumps (J : Mask n) := univ.filter (fun i => J i = true)
def later (J : Mask n) (i : Fin (n+1)) := ∃ j ∈ jumps J, i < j
abbrev Levels (J : Mask n) := {i // i ∈ jumps J ∧ later J i} → ℤ
abbrev Free (J : Mask n) := {i // i ∉ jumps J} → ℤ

def record (J : Mask n) {s : Fin (n+1) → ℤ} (v : compatible s) : Levels J :=
  fun i => height v.val i.val

def readFree (J : Mask n) {s : Fin (n+1) → ℤ} (v : compatible s) : Free J :=
  fun i => v.val i.val

/-- At every jump except the last, impose the specified prefix sum.
At the last jump impose the terminal sum, leaving its own height free. -/
def stopAt (J : Mask n) (i : Fin (n+1)) : Fin (n+1) := by
  classical
  exact if later J i then i else Fin.last n

lemma solve_levels (J : Mask n) (z target : Fin (n+1) → ℤ) (S : Finset (Fin (n+1)))
    (hs : S ⊆ jumps J) :
    ∃ v, (∀ i ∉ S, v i = z i) ∧ ∀ i ∈ S, height v (stopAt J i) = target i := by
  classical
  induction S using Finset.induction_on_max with
  | empty => exact ⟨z,fun _ _ => rfl,by simp⟩
  | insert i S lt ih =>
    obtain ⟨v,hv,he⟩ := ih (fun j hj => hs (mem_insert_of_mem hj))
    let δ := target i - height v (stopAt J i)
    let w (j) := v j + if j = i then δ else 0
    refine ⟨w,?_,?_⟩
    · intro j hj
      simp only [mem_insert,not_or] at hj
      simp [w,hj.1,hv j hj.2]
    · intro j hj
      have g (a : Fin (n+1)) : height w a = height v a + if i ≤ a then δ else 0 := by
        simp [height,partialSums,w,sum_add_distrib]
      rw [g]
      rcases mem_insert.mp hj with rfl|hj
      · have hi : j ≤ stopAt J j := by unfold stopAt; split <;> first | exact le_rfl | exact Fin.le_last _
        rw [if_pos hi]
        unfold δ
        omega
      · have h : later J j := ⟨i,hs (mem_insert_self _ _),lt j hj⟩
        have q : stopAt J j = j := by simp [stopAt,h]
        rw [he j hj,q,if_neg (lt j hj).not_ge,add_zero]

lemma terminal_unique (J : Mask n) {i j : Fin (n+1)} (hi : i ∈ jumps J) (hj : j ∈ jumps J)
    (a : ¬ later J i) (b : ¬ later J j) : i = j :=
  le_antisymm (le_of_not_gt fun h => b ⟨i,hi,h⟩) (le_of_not_gt fun h => a ⟨j,hj,h⟩)

#print axioms solve_levels
end LongRunVariance.Symbol

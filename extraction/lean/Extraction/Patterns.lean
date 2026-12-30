import Extraction.BlockChart
import Extraction.GapChart

noncomputable section
namespace Extraction
open List

theorem patterns (I : List Bool) :
    (∃ l m u, I = segment l m u) ∨
    ∃ (A B : List Bool) (r : ℕ), 1 ≤ r ∧ I = A ++ hole r ++ B := by
  induction I with
  | nil => exact .inl ⟨0,0,0,rfl⟩
  | cons b I h =>
    rcases h with ⟨l,m,u,rfl⟩|⟨A,B,r,hr,rfl⟩
    · cases b with
      | false => exact .inl ⟨l+1,m,u,by simp [segment,replicate_succ]⟩
      | true =>
        cases l with
        | zero => exact .inl ⟨0,m+1,u,by simp [segment,replicate_succ]⟩
        | succ l =>
          cases m with
          | zero =>
            exact .inl ⟨0,1,l+1+u,by simp [segment,replicate_add]⟩
          | succ m =>
            exact .inr ⟨[],replicate m true ++ replicate u false,l+1,by omega,
              by simp [segment,hole,replicate_succ]⟩
    · exact .inr ⟨b::A,B,r,hr,rfl⟩

lemma gap_pattern (A B : List Bool) (r : ℕ) :
    ∃ e : Equiv.Perm (Fin ((A++B).count true + (A++B).count false)),
      A ++ hole r ++ B = splice A.length (hole r)
        (ofFn (colors ((A++B).count true) ((A++B).count false) ∘ e)) := by
  obtain ⟨e,g⟩ := color_perm (A++B) rfl rfl
  exact ⟨e,by rw [g,splice,take_left,drop_left]⟩

lemma gap_count (A B : List Bool) (r : ℕ) :
    (A ++ hole r ++ B).count true = (A++B).count true + 2 := by
  simp [hole,count_cons,(count_other r).2]
  omega

lemma segment_count (l m u : ℕ) : (segment l m u).count true = m := by
  simp [segment,(count_other l).2,(count_other u).2]

#print axioms patterns
#print axioms gap_pattern
end Extraction

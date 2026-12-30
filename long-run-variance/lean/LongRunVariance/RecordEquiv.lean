import LongRunVariance.Records

noncomputable section
namespace LongRunVariance.Symbol
open Finset
variable {n : ℕ}

lemma record_injective (J : Mask n) (s : Fin (n+1) → ℤ) :
    Function.Injective (fun v : compatible s => (record J v,readFree J v)) := by
  classical
  intro v w h
  have hr : record J v = record J w := congrArg Prod.fst h
  have hf : readFree J v = readFree J w := congrArg Prod.snd h
  apply Subtype.ext
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hj : i ∈ jumps J
    · have eq : height v.val (stopAt J i) = height w.val (stopAt J i) := by
        unfold stopAt
        split
        · rename_i h
          exact congrFun hr ⟨i,hj,h⟩
        · exact v.property.trans w.property.symm
      have mem : i ∈ Iic (stopAt J i) := by
        rw [mem_Iic]
        unfold stopAt
        split <;> first | exact le_rfl | exact Fin.le_last _
      have rest : (∑ j ∈ (Iic (stopAt J i)).erase i, v.val j) =
          ∑ j ∈ (Iic (stopAt J i)).erase i, w.val j := by
        refine sum_congr rfl fun j hg => ?_
        obtain ⟨ne,le⟩ := mem_erase.mp hg
        rcases lt_or_gt_of_ne ne with a|a
        · exact ih j a
        · have free : j ∉ jumps J := by
            intro jump
            have late : later J i := ⟨j,jump,a⟩
            rw [mem_Iic,show stopAt J i = i by simp [stopAt,late]] at le
            exact a.not_ge le
          exact congrFun hf ⟨j,free⟩
      unfold height partialSums at eq
      rw [← add_sum_erase _ v.val mem,← add_sum_erase _ w.val mem,rest] at eq
      exact add_right_cancel eq
    · exact congrFun hf ⟨i,hj⟩

lemma record_surjective (J : Mask n) (s : Fin (n+1) → ℤ) (hj : (jumps J).Nonempty) :
    Function.Surjective (fun v : compatible s => (record J v,readFree J v)) := by
  classical
  rintro ⟨r,f⟩
  let z (i) := if h : i ∈ jumps J then (0:ℤ) else f ⟨i,h⟩
  let target (i) := if h : i ∈ jumps J ∧ later J i then r ⟨i,h⟩ else s (Fin.last n)
  obtain ⟨v,hv,he⟩ := solve_levels J z target (jumps J) (Subset.refl _)
  let k := (jumps J).max' hj
  have hk : k ∈ jumps J := max'_mem _ _
  have last : ¬ later J k := by
    rintro ⟨j,hj,h⟩
    exact h.not_ge (le_max' _ _ hj)
  have term : height v (Fin.last n) = s (Fin.last n) := by
    simpa [stopAt,target,last] using he k hk
  refine ⟨⟨v,term⟩,Prod.ext ?_ ?_⟩
  · funext i
    change height v i.val = r i
    simpa [stopAt,target,i.property.1,i.property.2] using he i.val i.property.1
  · funext i
    change v i.val = f i
    rw [hv i.val i.property]
    simp [z,i.property]

def recordEquiv (J : Mask n) (s : Fin (n+1) → ℤ) (hj : (jumps J).Nonempty) :
    compatible s ≃ Levels J × Free J :=
  Equiv.ofBijective _ ⟨record_injective J s,record_surjective J s hj⟩

#print axioms recordEquiv
end LongRunVariance.Symbol

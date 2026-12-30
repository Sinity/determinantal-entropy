import Extraction.RankLaw

noncomputable section
namespace Extraction
open List
variable {m n : ℕ}

def splice {α : Type} (d : ℕ) (v b : List α) := b.take d ++ v ++ b.drop d

lemma splice_map {α β : Type} (d : ℕ) (v b : List α) (f : α → β) :
    (splice d v b).map f = splice d (v.map f) (b.map f) := by
  simp [splice,List.map_take,List.map_drop]

lemma splice_perm {α : Type} (d : ℕ) (v b : List α) : (splice d v b).Perm (v ++ b) := by
  unfold splice
  apply (perm_append_comm.append_right _).trans
  rw [List.append_assoc,List.take_append_drop]

lemma before_slot (d : ℕ) (b : Tuple n) (x : ℝ) :
    x ∈ (ofFn b).take d ↔ ∃ j : Fin n, j.val < d ∧ b j = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i,h,rfl⟩
    simp only [length_take,length_ofFn] at h
    exact ⟨⟨i,by omega⟩,by simp; omega,by simp⟩
  · rintro ⟨i,h,rfl⟩
    exact ⟨i.val,by simp; omega,by simp⟩

lemma after_slot (d : ℕ) (b : Tuple n) (x : ℝ) :
    x ∈ (ofFn b).drop d ↔ ∃ j : Fin n, d ≤ j.val ∧ b j = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i,h,rfl⟩
    simp only [length_drop,length_ofFn] at h
    exact ⟨⟨d+i,by omega⟩,by simp,by simp⟩
  · rintro ⟨i,h,rfl⟩
    refine ⟨i.val-d,by simp; omega,?_⟩
    simp [Nat.add_sub_of_le h]

lemma splice_order (d : ℕ) (a : Tuple m) (b : Tuple n) :
    (splice d (ofFn a) (ofFn b)).Pairwise (· < ·) ↔ StrictMono a ∧ Fits d a b := by
  have g : StrictMono b ↔ ((ofFn b).take d).Pairwise (· < ·) ∧
      ((ofFn b).drop d).Pairwise (· < ·) ∧
      ∀ x ∈ (ofFn b).take d, ∀ y ∈ (ofFn b).drop d, x < y := by
    rw [← List.pairwise_append,List.take_append_drop,List.pairwise_ofFn]
    rfl
  rw [splice,List.pairwise_append,List.pairwise_append,List.pairwise_ofFn,Fits,g]
  constructor
  · rintro ⟨⟨hl,ha,la⟩,hr,ar⟩
    refine ⟨ha,⟨hl,hr,fun x hx => ar x (mem_append_left _ hx)⟩,fun i j => ?_⟩
    have hi := List.mem_ofFn.mpr (Set.mem_range_self (f := a) i)
    split
    · exact la _ ((before_slot _ _ _).mpr ⟨j,by assumption,rfl⟩) _ hi
    · exact ar _ (mem_append_right _ hi) _ ((after_slot _ _ _).mpr ⟨j,by omega,rfl⟩)
  · rintro ⟨ha,⟨hl,hr,lr⟩,h⟩
    refine ⟨⟨hl,ha,?_⟩,hr,?_⟩
    · intro x hx y hy
      obtain ⟨j,hj,rfl⟩ := (before_slot _ _ _).mp hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
      simpa only [hj,if_true] using h i j
    intro x hx y hy
    rcases List.mem_append.mp hx with hx|hx
    · exact lr x hx y hy
    obtain ⟨j,hj,rfl⟩ := (after_slot _ _ _).mp hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    simpa only [if_neg (not_lt.mpr hj)] using h i j

#print axioms splice_order
end Extraction

namespace Extraction
open List
variable {m n : ℕ}

lemma list_pairwise (b : List ℝ) : StrictMono b.get ↔ b.Pairwise (· < ·) := by
  change (∀ ⦃i j⦄, i < j → b.get i < b.get j) ↔ _
  rw [← List.pairwise_ofFn,List.ofFn_get]

lemma splice_density (d : ℕ) (w : ℝ → ℝ) (a : Tuple m) (b : Tuple n) :
    listOrdered w (splice d (ofFn a) (ofFn b)) = inserted d w a b := by
  have g := (list_pairwise _).trans (splice_order d a b)
  have f : density w (splice d (ofFn a) (ofFn b)).get = density w (Fin.append a b) := by
    apply density_list
    rw [ofFn_get,ofFn_fin_append]
    exact splice_perm _ _ _
  unfold listOrdered ordered inserted
  by_cases h : StrictMono a ∧ Fits d a b
  · rw [if_pos (g.mpr h),if_pos h,f]
  rw [if_neg (mt g.mp h),if_neg h]

#print axioms splice_density
end Extraction

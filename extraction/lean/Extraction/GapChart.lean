import Extraction.Splice
import Extraction.Colors

noncomputable section
namespace Extraction
open List Rank Set
variable {k n r : ℕ}

def middle (r n : ℕ) (x y : ℝ) : List (Rank r n) :=
  fixed x :: (ofFn first ++ [fixed y])

def hole (r : ℕ) : List Bool := true :: (replicate r false ++ [true])

lemma middle_value (u : Tuple r) (z : Tuple n) (x y : ℝ) :
    (middle r n x y).map (value u z) = ofFn (innerRanks x y u) := by
  rw [innerRanks,Fin.snoc_eq_append,ofFn_cons,ofFn_fin_append]
  simp [middle,value,Function.comp_def]

lemma middle_mask (r n : ℕ) (x y : ℝ) : (middle r n x y).map kept = hole r := by
  simp [middle,hole,kept,Function.comp_def,ofFn_const]

lemma middle_perm (r n : ℕ) (x y : ℝ) :
    (middle r n x y).Perm ([fixed x,fixed y] ++ ofFn first) :=
  List.Perm.cons _ perm_append_comm

lemma gap_labels (d r : ℕ) (e : Equiv.Perm (Fin (k+n))) (a : Tuple k) (x y : ℝ) :
    (splice d (middle r n x y) (exterior r e a)).Perm (labels (joinRanks a ![x,y]) r n) := by
  apply (splice_perm _ _ _).trans
  apply ((middle_perm _ _ _ _).append (exterior_labels _ _ _)).trans
  rw [labels,join_append,ofFn_fin_append,two_list,map_append]
  let A : List (Rank r n) := (ofFn a).map fixed
  let B : List (Rank r n) := [fixed x,fixed y]
  let C : List (Rank r n) := ofFn first
  let D : List (Rank r n) := ofFn second
  change ((B ++ C) ++ (A ++ D)).Perm ((A ++ B) ++ (C ++ D))
  simpa only [List.append_assoc] using
    (perm_append_comm (l₁ := B ++ C) (l₂ := A)).append_right D

lemma slot_inner {d : ℕ} {b : Tuple n} {x y : ℝ} (hx : x ∈ slot d b) (hy : y ∈ slot d b)
    {u : Tuple r} (hu : u ∈ pack r (Ioo x y)) : ∀ i, innerRanks x y u i ∈ slot d b := by
  rw [innerRanks,Fin.snoc_eq_append]
  refine cons_all (P := fun t => t ∈ slot d b) hx
    (append_all (P := fun t => t ∈ slot d b) ?_ ?_)
  · intro i
    apply mem_iInter.mpr
    intro j
    have l := mem_iInter.mp hx j
    have h := mem_iInter.mp hy j
    split_ifs at l h ⊢
    · exact lt_trans l (hu.2 i).1
    · exact lt_trans (hu.2 i).2 h
  · intro j
    rw [show j = 0 by omega]
    exact hy

theorem gap_top {ρ : ∀ n, Tuple n → ℝ} {w : ℝ → ℝ} {c : ℝ}
    (d r : ℕ) (e : Equiv.Perm (Fin (k+n)))
    (law : TopLaw (splice d (hole r) (ofFn (colors k n ∘ e))) ρ w c)
    (a : Tuple k) (z : Tuple n) (hz : StrictMono (place e a z)) {x y : ℝ}
    (hx : x ∈ slot d (place e a z)) (hy : y ∈ slot d (place e a z)) (xy : x < y) :
    lastPair ρ a x y = c * gapMarginal d r w e a x y := by
  obtain ⟨u,hu⟩ := pack_nonempty r isOpen_Ioo (Set.nonempty_Ioo.mpr xy)
  have f := (in_slot _ _ _).mpr ⟨hz,slot_inner hx hy hu⟩
  have g := (splice_order _ _ _).mpr ⟨(inner_order _ _ _).mpr ⟨xy,hu⟩,f⟩
  rw [lastPair,law _ _ (gap_labels d r e a x y) ?_ ?_]
  · simp_rw [splice_map,middle_value,exterior_value,splice_density]
    rfl
  · rw [splice_map,middle_mask,exterior_colors]
  · refine ⟨u,z,?_⟩
    rw [splice_map,middle_value,exterior_value]
    exact g.imp (fun h => le_of_lt h)

#print axioms gap_top
end Extraction

import Extraction.RankLaw

noncomputable section
namespace Extraction
open List Rank
variable {m p q : ℕ}

def fill : List Bool → List ℝ → List ℝ → List ℝ
  | [], _, _ => []
  | true :: I, x, z => x.headD 0 :: fill I x.tail z
  | false :: I, x, z => z.headD 0 :: fill I x z.tail

def fixedAt : Rank p q → Option ℝ
  | fixed t => some t
  | _ => none

def omittedAt : Rank p q → Option (Fin p ⊕ Fin q)
  | first i => some (.inl i)
  | second j => some (.inr j)
  | _ => none

lemma fill_labels (L : List (Rank p q)) (u : Tuple p) (z : Tuple q) :
    fill (L.map kept) (L.filterMap fixedAt)
      ((L.filterMap omittedAt).map (Sum.elim u z)) = L.map (value u z) := by
  induction L with
  | nil => rfl
  | cons a L ih => cases a <;> simp [List.filterMap_cons,fill,kept,fixedAt,omittedAt,value,ih]

lemma fixed_sublist (L : List (Rank p q)) (u : Tuple p) (z : Tuple q) :
    (L.filterMap fixedAt).Sublist (L.map (value u z)) := by
  induction L with
  | nil => exact .slnil
  | cons a L ih =>
    cases a
    · exact ih.cons₂ _
    · exact ih.cons _
    · exact ih.cons _

lemma fixed_order (a : Tuple m) (L : List (Rank p q)) (lab : L.Perm (labels a p q))
    (ok : ∃ (u : Tuple p) (z : Tuple q), (L.map (value u z)).Pairwise (· ≤ ·)) :
    L.filterMap fixedAt = ofFn (a ∘ _root_.Tuple.sort a) := by
  obtain ⟨u,z,h⟩ := ok
  have g : (L.filterMap fixedAt).Perm (ofFn a) := by
    simpa [labels,List.filterMap_map,Function.comp_def,fixedAt,List.ofFn_eq_map,-List.map_ofFn] using
      lab.filterMap fixedAt
  exact (g.trans ((_root_.Tuple.sort a).ofFn_comp_perm a).symm).eq_of_pairwise'
    (h.sublist (fixed_sublist L u z)) (_root_.Tuple.monotone_sort a).sortedLE_ofFn.pairwise

lemma omitted_perm (a : Tuple m) (L : List (Rank p q)) (lab : L.Perm (labels a p q)) :
    (L.filterMap omittedAt).Perm
      (ofFn (Sum.inl : Fin p → Fin p ⊕ Fin q) ++ ofFn Sum.inr) := by
  simpa [labels,List.filterMap_map,Function.comp_def,omittedAt,List.ofFn_eq_map,-List.map_ofFn] using
    lab.filterMap omittedAt

#print axioms fixed_order
#print axioms omitted_perm
end Extraction

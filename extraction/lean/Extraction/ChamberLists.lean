import Extraction.DensityExpansion
import Extraction.TwoTails
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section
namespace Extraction
open List
variable {m n : ℕ}

lemma density_list (w : ℝ → ℝ) {a : Tuple m} {b : Tuple n}
    (h : List.Perm (ofFn a) (ofFn b)) : density w a = density w b := by
  have e : m = n := by simpa using h.length_eq
  subst n
  have eq : a ∘ _root_.Tuple.sort a = b ∘ _root_.Tuple.sort b :=
    ofFn_injective <| ((((_root_.Tuple.sort a).ofFn_comp_perm a).trans h).trans
      ((_root_.Tuple.sort b).ofFn_comp_perm b).symm).eq_of_pairwise'
        (_root_.Tuple.monotone_sort a).sortedLE_ofFn.pairwise
        (_root_.Tuple.monotone_sort b).sortedLE_ofFn.pairwise
  rw [← density_perm w a (_root_.Tuple.sort a),eq,density_perm]

lemma increasing_append {a : Tuple m} {b : Tuple n} :
    StrictMono (Fin.append a b) ↔ StrictMono a ∧ StrictMono b ∧ ∀ i j, a i < b j := by
  change (∀ ⦃i j⦄, i < j → Fin.append a b i < Fin.append a b j) ↔ _
  rw [← List.pairwise_ofFn,List.ofFn_fin_append,List.pairwise_append]
  simp only [List.pairwise_ofFn,List.mem_ofFn,Set.mem_range,forall_exists_index,
    forall_apply_eq_imp_iff₂]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h i j => h _ i rfl _ j rfl,?_⟩
  rintro h _ i rfl _ j rfl
  exact h i j

lemma two_list (x y : ℝ) : ofFn ![x,y] = [x,y] := by
  simp [List.ofFn_succ]

lemma increasing_two (x y : ℝ) : StrictMono ![x,y] ↔ x < y := by
  change (∀ ⦃i j⦄, i < j → ![x,y] i < ![x,y] j) ↔ _
  rw [← List.pairwise_ofFn,two_list]
  simp

#print axioms density_list
#print axioms increasing_append
end Extraction

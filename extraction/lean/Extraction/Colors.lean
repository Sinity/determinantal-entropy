import Extraction.RankLaw

noncomputable section
namespace Extraction
open List
variable {k n r : ℕ}

def colors (k n : ℕ) := Fin.append (fun _ : Fin k => true) (fun _ : Fin n => false)

lemma count_bools (I : List Bool) : I.count true + I.count false = I.length := by
  induction I with
  | nil => simp
  | cons b I h => cases b <;> simp [List.count_cons] <;> omega

lemma count_other (k : ℕ) : (replicate k true).count false = 0 ∧
    (replicate k false).count true = 0 := by
  induction k with
  | zero => simp
  | succ k h => simp [replicate_succ,count_cons,h.1,h.2]

lemma color_perm (I : List Bool) (a : I.count true = k) (b : I.count false = n) :
    ∃ e : Equiv.Perm (Fin (k+n)), ofFn (colors k n ∘ e) = I := by
  have len : I.length = k+n := by rw [← count_bools,a,b]
  let v (i : Fin (k+n)) := I.get (i.cast len.symm)
  have hv : ofFn v = I := by
    apply List.ext_getElem
    · simp [len]
    intro i hi hj
    simp [v]
  let u := colors k n
  have h : (ofFn u).Perm (ofFn v) := by
    rw [hv,perm_iff_count]
    intro t
    cases t <;> simp [u,colors,ofFn_fin_append,ofFn_const,a,b,(count_other k).1,(count_other n).2]
  let s := _root_.Tuple.sort u
  let t := _root_.Tuple.sort v
  have eq : u ∘ s = v ∘ t := ofFn_injective <|
    (((s.ofFn_comp_perm u).trans h).trans (t.ofFn_comp_perm v).symm).eq_of_pairwise'
      (_root_.Tuple.monotone_sort u).sortedLE_ofFn.pairwise
      (_root_.Tuple.monotone_sort v).sortedLE_ofFn.pairwise
  refine ⟨t.symm.trans s,?_⟩
  have f : u ∘ (t.symm.trans s) = v := by
    funext i
    simpa using congrFun eq (t.symm i)
  rw [show colors k n = u by rfl,f,hv]

def exterior (r : ℕ) (e : Equiv.Perm (Fin (k+n))) (a : Tuple k) : List (Rank r n) :=
  ofFn (Fin.append (Rank.fixed ∘ a) Rank.second ∘ e)

lemma exterior_labels (r : ℕ) (e : Equiv.Perm (Fin (k+n))) (a : Tuple k) :
    (exterior r e a).Perm ((ofFn a).map Rank.fixed ++ ofFn Rank.second) := by
  rw [exterior,List.map_ofFn,← ofFn_fin_append]
  exact e.ofFn_comp_perm _

lemma exterior_colors (r : ℕ) (e : Equiv.Perm (Fin (k+n))) (a : Tuple k) :
    (exterior r e a).map Rank.kept = ofFn (colors k n ∘ e) := by
  rw [exterior,List.map_ofFn]
  apply congrArg ofFn
  funext i
  simp only [Function.comp_apply,colors]
  generalize e i = j
  induction j using Fin.addCases <;> simp [Rank.kept]

lemma exterior_value (e : Equiv.Perm (Fin (k+n))) (a : Tuple k) (u : Tuple r) (z : Tuple n) :
    (exterior r e a).map (Rank.value u z) = ofFn (place e a z) := by
  rw [exterior,List.map_ofFn]
  apply congrArg ofFn
  funext i
  simp only [place,Function.comp_apply]
  generalize e i = j
  induction j using Fin.addCases <;> simp [Rank.value]

#print axioms color_perm
end Extraction

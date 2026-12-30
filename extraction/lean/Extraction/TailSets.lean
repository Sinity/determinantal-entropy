import Extraction.TwoTails

noncomputable section
namespace Extraction
open Set
variable {k : ℕ}

lemma tuple_order_open (l : ℕ) : IsOpen {z : Tuple l | StrictMono z} := by
  let V (i j : Fin l) := {z : Tuple l | i < j → z i < z j}
  have v (i j) : IsOpen (V i j) := by
    by_cases h : i < j
    · simp only [V,h,true_implies]
      exact isOpen_lt (continuous_apply _) (continuous_apply _)
    · simp [V,h]
  rw [show {z : Tuple l | StrictMono z} = ⋂ i, ⋂ j, V i j by
    ext z; simp [V,StrictMono]]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (v i)

lemma lower_open (l : ℕ) (a : Tuple k) (x : ℝ) : IsOpen (lowerSet l a x) := by
  have e : lowerSet l a x = {z : Tuple l | StrictMono z} ∩
      ((⋂ i, {z : Tuple l | z i < x}) ∩ (⋂ i, ⋂ j, {z : Tuple l | z i < a j})) := by
    ext; simp [lowerSet]
  rw [e]
  exact (tuple_order_open l).inter ((isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_apply i) continuous_const).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_apply i) continuous_const))

lemma upper_open (u : ℕ) (y : ℝ) : IsOpen (upperSet u y) := by
  have e : upperSet u y = {z : Tuple u | StrictMono z} ∩ (⋂ i, {z : Tuple u | y < z i}) := by
    ext; simp [upperSet]
  rw [e]
  exact (tuple_order_open u).inter (isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_apply i))

#print axioms lower_open
#print axioms upper_open
end Extraction

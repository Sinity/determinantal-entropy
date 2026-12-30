import Extraction
import Mathlib.LinearAlgebra.Matrix.Block

namespace Extraction
open Matrix
variable {F I : Type} [Field F] {E P : I → I → F}

theorem difference {n m : ℕ} (he : Separated E n) (hp : Separated P m) :
    Separated (fun x y => E x y - P x y) (n+m) := by
  obtain ⟨A,B,h⟩ := he
  obtain ⟨C,D,g⟩ := hp
  refine ⟨fun i => Fin.append (A i) (C i), fun j => Fin.append (B j) (fun t => -D j t), ?_⟩
  intro i j
  rw [Fin.sum_univ_add]
  simp [Fin.append_left,Fin.append_right,h,g,Finset.sum_neg_distrib,sub_eq_add_neg]

/-- Section 4. Agreement above the diagonal and strict disagreement below it
force unbounded cross rank. Only the interlacing tests are required. -/
theorem omitted_tail {n : ℕ} (he : Separated E n)
    (x y : Fin (n+5) → I)
    (above : ∀ i j, i < j → E (x i) (y j) = P (x i) (y j))
    (below : ∀ i, E (x i) (y i) ≠ P (x i) (y i)) :
    ¬ Separated P 4 := by
  intro hp
  let M := Matrix.of fun i j => E (x i) (y j) - P (x i) (y j)
  have hz : M.det = 0 := obstruction (difference he hp) (by omega) x y
  have h : M.IsLowerTriangular := fun i j hij => sub_eq_zero.mpr (above i j hij)
  rw [Matrix.det_of_isLowerTriangular M h] at hz
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (below i)) hz

#print axioms omitted_tail
end Extraction

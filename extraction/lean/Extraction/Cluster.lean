import Extraction.ChamberLists

noncomputable section
namespace Extraction
open MeasureTheory Matrix Finset
variable {m n : ℕ}

def links (a : Tuple m) (b : Tuple n) := ∏ i, ∏ j, (b j - a i)

lemma det_all (a : Tuple m) : (vandermonde a).det =
    ∏ i, ∏ j, if i < j then a j - a i else 1 := by
  rw [det_vandermonde]
  apply prod_congr rfl
  intro i _
  rw [← prod_filter,show univ.filter (i < ·) = Ioi i by ext; simp]

lemma det_join (a : Tuple m) (b : Tuple n) :
    (vandermonde (Fin.append a b)).det =
      (vandermonde a).det * (vandermonde b).det * links a b := by
  have g (i : Fin m) (j : Fin n) : Fin.castAdd n i < Fin.natAdd m j := by
    change i.val < m+j.val
    omega
  have f (i j : Fin m) : Fin.castAdd n i < Fin.castAdd n j ↔ i < j := Iff.rfl
  rw [det_all,Fin.prod_univ_add,det_all,det_all]
  simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right,f,g,
    show ∀ (i : Fin m) (j : Fin n), ¬Fin.natAdd m j < Fin.castAdd n i from
      fun i j => (g i j).not_gt,Fin.natAdd_lt_natAdd_iff,if_true,if_false,prod_const_one,
    one_mul,prod_mul_distrib,links]
  ring

def residual (w : ℝ → ℝ) (a : Tuple m) (b : Tuple n) :=
  density w b * (links a b)^2 * ∏ i, w (a i)

lemma density_join (w : ℝ → ℝ) (a : Tuple m) (b : Tuple n) :
    density w (Fin.append a b) = (vandermonde a).det^2 * residual w a b := by
  rw [density,det_join,Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,residual,density]
  ring

#print axioms density_join
end Extraction

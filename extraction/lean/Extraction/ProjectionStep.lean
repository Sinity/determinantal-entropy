import Extraction.Fubini
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace Extraction
open MeasureTheory Matrix Finset Equiv
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {K : X → X → ℝ} {N n : ℕ}

structure ProjectionLaw (μ : Measure X) (K : X → X → ℝ) (N : ℕ) : Prop where
  diag : Integrable (fun x => K x x) μ
  trace : (∫ x, K x x ∂μ) = N
  pair : ∀ a b, Integrable (fun x => K a x * K x b) μ
  reproduce : ∀ a b, (∫ x, K a x * K x b ∂μ) = K a b

def term (K : X → X → ℝ) (x : Fin n → X) (σ : Perm (Fin n)) :=
  ((Perm.sign σ : ℤ) : ℝ) * ∏ j, K (x (σ j)) (x j)

def insertTerm (K : X → X → ℝ) (x : Fin n → X) (i : Fin (n+1)) (σ : Perm (Fin n)) (y : X) :=
  term K (Fin.cons y x) (Perm.decomposeFin.symm (i,σ))

lemma expand_minor (K : X → X → ℝ) (x : Fin n → X) (y : X) :
    minor K (Fin.cons y x) = ∑ i, ∑ σ, insertTerm K x i σ y := by
  rw [minor,Matrix.det_apply',Finset.univ_perm_fin_succ,← Finset.univ_product_univ]
  simp only [Finset.sum_map,Equiv.toEmbedding_apply,Finset.sum_product,of_apply]
  rfl

lemma head_term (K : X → X → ℝ) (x : Fin n → X) (σ : Perm (Fin n)) (y : X) :
    insertTerm K x 0 σ y = K y y * term K x σ := by
  simp [insertTerm,term,Fin.prod_univ_succ,Perm.decomposeFin.symm_sign,
    Perm.decomposeFin_symm_apply_zero,Perm.decomposeFin_symm_apply_succ]
  <;> ring

/-- Inserting the new label in an existing edge flips the sign. Erasing
that edge from the product leaves a factor independent of the new point. -/
lemma split_term (K : X → X → ℝ) (x : Fin n → X) (σ : Perm (Fin n)) (i : Fin n) (y : X) :
    insertTerm K x (σ i).succ σ y =
      (K (x (σ i)) y * K y (x i)) *
      (-((Perm.sign σ : ℤ) : ℝ) * ∏ j ∈ univ.erase i, K (x (σ j)) (x j)) := by
  unfold insertTerm term
  rw [Fin.prod_univ_succ,← mul_prod_erase _ _ (mem_univ i)]
  simp only [Perm.decomposeFin_symm_apply_zero,Perm.decomposeFin_symm_apply_succ,
    Perm.decomposeFin.symm_sign,Fin.succ_ne_zero,if_false,Fin.cons_zero,Fin.cons_succ,
    Equiv.swap_apply_right,Units.val_mul,Units.val_neg,Units.val_one,Int.cast_mul,
    Int.cast_neg,Int.cast_one]
  have e : (∏ j ∈ univ.erase i,
      K ((Fin.cons y x : Fin (n+1) → X) (swap 0 (σ i).succ (σ j).succ)) (x j)) =
      ∏ j ∈ univ.erase i, K (x (σ j)) (x j) := by
    refine prod_congr rfl fun j hj => ?_
    have ne := σ.injective.ne (mem_erase.mp hj).1
    rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_injective _ |>.ne ne),Fin.cons_succ]
  rw [e]
  ring

#print axioms split_term
end Extraction

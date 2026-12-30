import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

noncomputable section
namespace Extraction
open Equiv Finset
variable {j m : ℕ}

def labelsAfter (σ : Perm (Fin m)) (x : Fin j ↪ Fin m) :=
  x.trans σ.toEmbedding

lemma average_same (f : (Fin j ↪ Fin m) → ℝ) (x y : Fin j ↪ Fin m) :
    (∑ σ : Perm (Fin m), f (labelsAfter σ x)) = ∑ σ : Perm (Fin m), f (labelsAfter σ y) := by
  obtain ⟨τ,h⟩ := Perm.exists_extending_pair x y x.injective y.injective
  let e : Perm (Fin m) ≃ Perm (Fin m) := Equiv.mulRight τ
  have eq (σ : Perm (Fin m)) : labelsAfter (e σ) x = labelsAfter σ y := by
    apply Function.Embedding.ext
    intro i
    change σ (τ (x i)) = σ (y i)
    rw [h]
  simpa only [eq] using (e.sum_comp (fun σ => f (labelsAfter σ x))).symm

lemma sum_labels (f : (Fin j ↪ Fin m) → ℝ) (x : Fin j ↪ Fin m) (h : j ≤ m) :
    (∑ σ : Perm (Fin m), f (labelsAfter σ x)) =
      ((m-j).factorial : ℝ) * ∑ y, f y := by
  have g (σ : Perm (Fin m)) : (∑ y, f (labelsAfter σ y)) = ∑ y, f y := by
    let e : (Fin j ↪ Fin m) ≃ (Fin j ↪ Fin m) :=
      ⟨labelsAfter σ,labelsAfter σ.symm,fun y => by ext; simp [labelsAfter],
        fun y => by ext; simp [labelsAfter]⟩
    exact e.sum_comp f
  have a : ∑ y : Fin j ↪ Fin m, ∑ σ : Perm (Fin m), f (labelsAfter σ y) =
      ∑ _y : Fin j ↪ Fin m, ∑ σ : Perm (Fin m), f (labelsAfter σ x) :=
    sum_congr rfl fun y _ => average_same f y x
  rw [sum_comm] at a
  simp_rw [g] at a
  haveI : Nonempty (Fin j ↪ Fin m) := ⟨x⟩
  apply mul_left_cancel₀ (by positivity : (Fintype.card (Fin j ↪ Fin m) : ℝ) ≠ 0)
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at a
  rw [← a,← mul_assoc,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,
    mul_comm (↑(m.descFactorial j) : ℝ),← Nat.cast_mul,Nat.factorial_mul_descFactorial h]

#print axioms sum_labels
end Extraction

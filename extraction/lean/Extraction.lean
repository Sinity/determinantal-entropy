import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The finite obstruction of Section 2 works over any field.
No Hermitian symmetry or positivity of the kernel is needed. -/
noncomputable section
namespace Extraction
open Matrix
variable {F I J : Type} [Field F]

/-- Every diagonal entry is nonzero. All principal pairs and triples vanish.
Allowing repeated indices avoids bookkeeping when applying the identities. -/
structure Residual (B : I → I → F) : Prop where
  diag : ∀ i, B i i ≠ 0
  pair : ∀ i j, B i i * B j j - B i j * B j i = 0
  triple : ∀ s i j, (Matrix.of fun p q : Fin 3 =>
    B (![s,i,j] p) (![s,i,j] q)).det = 0

lemma residual_rank_one {B : I → I → F} (h : Residual B) (s i j : I) :
    B s s * B i j = B i s * B s j := by
  have t := h.triple s i j
  simp [Matrix.det_fin_three] at t
  have u := h.pair s i
  have v := h.pair s j
  have w := h.pair i j
  have z : (B s s * B i j - B i s * B s j) *
      (B s s * B j i - B j s * B s i) = 0 := by
    linear_combination (B s s * B j j - B s j * B j s) * u - B s s * t
  rcases mul_eq_zero.mp z with e|e
  · exact sub_eq_zero.mp e
  have hn : B j i ≠ 0 := by
    intro he
    rw [he,mul_zero,sub_zero] at w
    exact mul_ne_zero (h.diag i) (h.diag j) w
  apply mul_right_cancel₀ (mul_ne_zero (h.diag s) hn)
  linear_combination -(B s s ^ 2) * w + B s s * B j j * u + B s i * B i s * v -
    B i s * B s j * e

def pair (K : I → I → F) (i j : I) := K i i * K j j - K i j * K j i

def Separated (P : I → I → F) (n : ℕ) : Prop :=
  ∃ (L R : I → Fin n → F), ∀ i j, P i j = ∑ t, L i t * R j t

lemma rank_test {P : I → I → F} {n : ℕ} (h : Separated P n)
    {m : ℕ} (x y : Fin m → I) :
    (Matrix.of fun i j => P (x i) (y j)).rank ≤ n := by
  obtain ⟨L,R,e⟩ := h
  let A := Matrix.of fun i t => L (x i) t
  let B := Matrix.of fun t j => R (y j) t
  have he : (Matrix.of fun i j => P (x i) (y j)) = A * B := by
    ext i j
    exact e _ _
  rw [he]
  exact (rank_mul_le_left A B).trans (by simpa using rank_le_card_width A)

lemma obstruction {P : I → I → F} {n m : ℕ} (h : Separated P n)
    (hm : n < m) (x y : Fin m → I) :
    (Matrix.of fun i j => P (x i) (y j)).det = 0 := by
  by_contra he
  have H := rank_test h x y
  rw [rank_of_det_ne_zero he,Fintype.card_fin] at H
  exact hm.not_ge H

lemma four_terms {K : I → I → F} (a b c d : I → F)
    (e : ∀ i j, K i j = a i * c j + b i * d j) : Separated (pair K) 4 := by
  refine ⟨fun i => ![a i*c i, a i*d i, b i*c i, b i*d i],
    fun j => ![b j*d j, -(b j*c j), -(a j*d j), a j*c j], ?_⟩
  intro i j
  simp [Fin.sum_univ_succ,pair,e]
  ring

theorem pivot {K B : I → I → F} (a c : I → F)
    (e : ∀ i j, K i j = a i * c j + B i j) (h : Residual B) (s : I) :
    Separated (pair K) 4 := by
  refine four_terms a (fun i => B i s) c (fun j => B s j / B s s) ?_
  intro i j
  rw [e,← mul_div_assoc,← residual_rank_one h s i j,mul_div_cancel_left₀ _ (h.diag s)]

#print axioms pivot
#print axioms obstruction
end Extraction

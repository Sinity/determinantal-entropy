-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Matrix

/-! # Word probabilities as determinants

The first half adapts `Past/Process.lean` from continuity/lean/remote-past (branch
public/determinantal-entropy, commit 4694fc02) from ℂ to all fields ℝ and ℂ. The second half is the
chain rule for reading a layer. -/
noncomputable section
namespace Bandwidth
open Finset Matrix
open scoped ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section ring
variable {R : Type*} [CommRing R]

/-- Row i of K when i is a one, of 1 - K when it is a zero. -/
def row (K : Matrix ι ι R) (i : ι) (b : Bool) : ι → R :=
  if b then K i else (1 : Matrix ι ι R) i - K i

def pattern (K : Matrix ι ι R) (x : ι → Bool) : Matrix ι ι R := of fun i => row K i (x i)

/-- The determinant that gives the probability of the word x. -/
def pdet (K : Matrix ι ι R) (x : ι → Bool) : R := (pattern K x).det

def sgn (b : Bool) : R := if b then 1 else -1

/-- The projection to the zeros of a word. -/
def zeros (x : ι → Bool) : Matrix ι ι R := diagonal fun i => if x i then 0 else 1

omit [Fintype ι] in
lemma zeros_herm [StarRing R] (x : ι → Bool) : (zeros x : Matrix ι ι R)ᴴ = zeros x := by
  rw [zeros, diagonal_conjTranspose]
  congr 1; ext i; cases h : x i <;> simp [h]

lemma zeros_sq (x : ι → Bool) : (zeros x : Matrix ι ι R) * zeros x = zeros x := by
  rw [zeros, diagonal_mul_diagonal]
  congr 1; ext i; cases h : x i <;> simp

/-- A pattern matrix is K - zeros with the rows of the zeros negated. -/
lemma pattern_eq (K : Matrix ι ι R) (x : ι → Bool) :
    pattern K x = diagonal (fun i => sgn (x i)) * (K - zeros x) := by
  ext i j
  rw [diagonal_mul]
  rcases eq_or_ne i j with rfl | hij
  · cases h : x i <;> simp [pattern, row, sgn, zeros, h]
  · cases h : x i <;> simp [pattern, row, sgn, zeros, h, hij]

lemma pdet_eq (K : Matrix ι ι R) (x : ι → Bool) :
    pdet K x = (∏ i, sgn (x i)) * (K - zeros x).det := by
  rw [pdet, pattern_eq, det_mul, det_diagonal]

/-- Complementing the kernel and the word. -/
lemma pdet_compl (K : Matrix ι ι R) (x : ι → Bool) : pdet (1 - K) (fun i => !x i) = pdet K x := by
  unfold pdet
  congr 1
  ext i j
  cases h : x i <;> simp [pattern, row, h]

lemma pdet_map {S : Type*} [CommRing S] (f : R →+* S) (K : Matrix ι ι R) (x : ι → Bool) :
    pdet (K.map f) x = f (pdet K x) := by
  rw [pdet, pdet, RingHom.map_det]
  congr 1
  ext i j
  cases h : x i <;> simp [pattern, row, h, Matrix.one_apply, apply_ite f]

/-- Sums over the words with ones on S are principal minors. -/
theorem inclusion (K : Matrix ι ι R) (S : Finset ι) :
    ∑ x : ι → Bool with ∀ i ∈ S, x i = true, pdet K x =
      (K.submatrix (Subtype.val : S → ι) Subtype.val).det := by
  let A (i : ι) : Finset Bool := if i ∈ S then {true} else univ
  let D := (Matrix.detRowAlternating (n := ι) (R := R)).toMultilinearMap
  have e := D.map_sum_finset (fun i b => row K i b) A
  have f : Fintype.piFinset A = univ.filter fun x : ι → Bool => ∀ i ∈ S, x i = true := by
    ext x
    simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and, A]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ S <;> simp [h]
  rw [f] at e
  refine e.symm.trans ?_
  let M : Matrix ι ι R := of fun i => if i ∈ S then K i else (1 : Matrix ι ι R) i
  have g : (fun i => ∑ b ∈ A i, row K i b) = M := by
    funext i j
    by_cases h : i ∈ S
    · simp [A, M, h, row]
    · simp [A, M, h, row]
  rw [g]
  change M.det = _
  rw [twoBlockTriangular_det M (· ∈ S)]
  · have a : toBlock M (· ∈ S) (· ∈ S) = K.submatrix (Subtype.val : S → ι) Subtype.val := by
      ext i j
      simp [M, toBlock, i.2]
    have b : toBlock M (fun i => ¬i ∈ S) (fun i => ¬i ∈ S) = 1 := by
      ext i j
      simp [M, toBlock, i.2, Matrix.one_apply, Subtype.ext_iff]
    rw [a, b, det_one, mul_one]
    convert rfl
  · intro i hi j hj
    have : i ≠ j := fun h => hi (h ▸ hj)
    simp [M, hi, this]

lemma pdet_sum (K : Matrix ι ι R) : ∑ x, pdet K x = 1 := by
  simpa using inclusion K ∅

/-- Inclusion sums determine a function on words. -/
theorem word_ext {p r : (ι → Bool) → R}
    (h : ∀ S : Finset ι, ∑ x : ι → Bool with ∀ i ∈ S, x i = true, p x =
      ∑ x : ι → Bool with ∀ i ∈ S, x i = true, r x) : p = r := by
  let N (x : ι → Bool) : ℕ := #{i | x i = false}
  suffices ∀ n, ∀ x, N x = n → p x = r x from funext fun x => this _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    let S : Finset ι := {i | x i = true}
    have hm : x ∈ ({y | ∀ i ∈ S, y i = true} : Finset (ι → Bool)) := by simp [S]
    have := h S
    rw [← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm] at this
    have e : ∑ y ∈ ({y | ∀ i ∈ S, y i = true} : Finset (ι → Bool)).erase x, p y =
        ∑ y ∈ ({y | ∀ i ∈ S, y i = true} : Finset (ι → Bool)).erase x, r y := by
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hne, hy⟩ := mem_erase.mp hy
      have hy : ∀ i, x i = true → y i = true := by simpa [S] using hy
      refine ih (N y) ?_ y rfl
      rw [← hx]
      refine card_lt_card ⟨fun i hi => ?_, fun hs => hne ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hi ⊢
        by_contra hc
        rw [hy i (by simpa using hc)] at hi
        exact Bool.noConfusion hi
      · funext i
        cases hxi : x i
        · have := hs (show i ∈ ({i | x i = false} : Finset ι) by simp [hxi])
          simpa using this
        · exact hy i hxi
    rw [e] at this
    exact add_right_cancel this

/-- Marginals of the word law. -/
theorem marginal {e : κ → ι} (he : Function.Injective e) (K : Matrix ι ι R) (x : κ → Bool) :
    ∑ y : ι → Bool with (fun i => y (e i)) = x, pdet K y = pdet (K.submatrix e e) x := by
  revert x
  rw [← funext_iff]
  refine word_ext fun S => ?_
  rw [inclusion]
  have a : ∑ x : κ → Bool with ∀ i ∈ S, x i = true,
      ∑ y : ι → Bool with (fun i => y (e i)) = x, pdet K y =
      ∑ y : ι → Bool with ∀ i ∈ S.map ⟨e, he⟩, y i = true, pdet K y := by
    rw [← sum_fiberwise_of_maps_to (s := {y : ι → Bool | ∀ i ∈ S.map ⟨e, he⟩, y i = true})
      (t := {x : κ → Bool | ∀ i ∈ S, x i = true}) (g := fun y i => y (e i))]
    · refine sum_congr rfl fun x hx => sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      constructor
      · rintro rfl
        exact ⟨by simpa using hx, rfl⟩
      · exact fun h => h.2
    · intro y hy
      simpa using hy
  rw [a, inclusion]
  let E : S ≃ (S.map ⟨e, he⟩ : Finset ι) := S.equivMap ⟨e, he⟩
  rw [← det_submatrix_equiv_self E]
  rfl

/-- Renaming the sites. -/
lemma pdet_equiv (e : κ ≃ ι) (K : Matrix ι ι R) (x : ι → Bool) :
    pdet (K.submatrix e e) (x ∘ e) = pdet K x := by
  rw [pdet, pdet, ← det_submatrix_equiv_self e]
  congr 1
  ext i j
  cases h : x (e i) <;> simp [pattern, row, h, Matrix.one_apply]

/-- Marginals on the first summand. -/
lemma marginal_inl (K : Matrix (ι ⊕ κ) (ι ⊕ κ) R)
    (x : ι → Bool) :
    ∑ y : κ → Bool, pdet K (Sum.elim x y) = pdet K.toBlocks₁₁ x := by
  rw [show K.toBlocks₁₁ = K.submatrix Sum.inl Sum.inl from rfl, ← marginal Sum.inl_injective]
  refine sum_bij (fun y _ => Sum.elim x y) (fun y _ => by simp) (fun y _ z _ h => ?_)
    (fun z hz => ⟨fun k => z (Sum.inr k), mem_univ _, ?_⟩) fun _ _ => rfl
  · simpa using congrArg (fun f => f ∘ Sum.inr) h
  · have hz := (mem_filter.mp hz).2
    ext (i | k)
    · simpa using (congrFun hz i).symm
    · rfl

end ring

section field
variable {F : Type*} [Field F]

/-- The kernel of the unread sites after the word s on the layer ι. -/
def schur (K : Matrix (ι ⊕ κ) (ι ⊕ κ) F) (s : ι → Bool) : Matrix κ κ F :=
  K.toBlocks₂₂ - K.toBlocks₂₁ * (K.toBlocks₁₁ - zeros s)⁻¹ * K.toBlocks₁₂

omit [DecidableEq ι] in
lemma sgn_prod_ne (s : ι → Bool) : (∏ i, sgn (s i) : F) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  cases s i <;> simp [sgn]

lemma core_unit {A : Matrix ι ι F} {s : ι → Bool} (h : pdet A s ≠ 0) :
    IsUnit (A - zeros s).det := by
  rw [pdet_eq] at h
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h)

/-- The chain rule: first the word s on the layer, then w on the other sites. -/
theorem chain (K : Matrix (ι ⊕ κ) (ι ⊕ κ) F) {s : ι → Bool} (h : pdet K.toBlocks₁₁ s ≠ 0)
    (w : κ → Bool) :
    pdet K (Sum.elim s w) = pdet K.toBlocks₁₁ s * pdet (schur K s) w := by
  have hu := core_unit h
  have := invertibleOfIsUnitDet _ hu
  have e : K - zeros (Sum.elim s w) = fromBlocks (K.toBlocks₁₁ - zeros s) K.toBlocks₁₂ K.toBlocks₂₁
      (K.toBlocks₂₂ - zeros w) := by
    ext (i | i) (j | j) <;>
      simp [zeros, diagonal_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂] <;> congr
  rw [pdet_eq, pdet_eq, pdet_eq, e, det_fromBlocks₁₁, invOf_eq_nonsing_inv, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, schur]
  rw [sub_right_comm]
  ring

/-- A rank one change of the kernel. -/
theorem pdet_rank_one (A : Matrix ι ι F) (u v : ι → F) {s : ι → Bool} (h : pdet A s ≠ 0) :
    pdet (A + vecMulVec u v) s = pdet A s * (1 + v ⬝ᵥ (A - zeros s)⁻¹ *ᵥ u) := by
  have hu := core_unit h
  rw [pdet_eq, pdet_eq, add_sub_right_comm, vecMulVec_eq Unit, det_add_mul _ _ hu, mul_assoc]
  congr 2
  rw [det_unique (n := Unit)]
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply, dotProduct, mulVec]

end field
end Bandwidth

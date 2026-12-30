import Extraction

noncomputable section
namespace Extraction
open Matrix
variable {F I J : Type} [Field F] [Fintype J] [DecidableEq J]

/-- Joint minor for a fixed family of anchors and a variable list of sites. -/
def joint (A : Matrix J J F) (R : J → I → F) (C : I → J → F)
    (K : I → I → F) {n : ℕ} (x : Fin n → I) :=
  (Matrix.fromBlocks A (Matrix.of fun i j => R i (x j))
    (Matrix.of fun i j => C (x i) j) (Matrix.of fun i j => K (x i) (x j))).det

def reduce (A : Matrix J J F) [Invertible A] (R : J → I → F) (C : I → J → F)
    (K : I → I → F) (i j : I) :=
  K i j - ∑ q, (∑ p, C i p * (⅟A) p q) * R q j

lemma schur (A : Matrix J J F) [Invertible A] (R : J → I → F) (C : I → J → F)
    (K : I → I → F) {n : ℕ} (x : Fin n → I) :
    joint A R C K x = A.det * (Matrix.of fun i j => reduce A R C K (x i) (x j)).det := by
  unfold joint
  rw [Matrix.det_fromBlocks₁₁]
  congr 2

theorem rank_obstruction (A : Matrix Unit Unit F) (ha : A.det ≠ 0)
    (R : Unit → I → F) (C : I → Unit → F) (K : I → I → F)
    (s : I) (h2 : ∀ i, joint A R C K ![i] ≠ 0)
    (h3 : ∀ i j, joint A R C K ![i,j] = 0)
    (h4 : ∀ i j k, joint A R C K ![i,j,k] = 0) : Separated (pair K) 4 := by
  letI := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr ha)
  let B := reduce A R C K
  have res : Residual B := by
    constructor
    · intro i
      have t := h2 i
      rw [schur] at t
      have H := right_ne_zero_of_mul t
      simpa [Matrix.det_unique, B] using H
    · intro i j
      have t := h3 i j
      rw [schur] at t
      simpa [Matrix.det_fin_two, B] using (mul_eq_zero.mp t).resolve_left ha
    · intro i j k
      have t := h4 i j k
      rw [schur] at t
      exact (mul_eq_zero.mp t).resolve_left ha
  apply pivot (fun i => C i () * (⅟A) () ()) (R ()) _ res s
  intro i j
  simp [B,reduce]

#print axioms rank_obstruction
end Extraction

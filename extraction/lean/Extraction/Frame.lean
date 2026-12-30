import Extraction.ProjectionStep
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section
namespace Extraction
open MeasureTheory Matrix Finset
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {N n : ℕ}

def frame (u v : Fin N → X → ℝ) (x y : X) := ∑ i, u i x * v i y

theorem frame_projection (u v : Fin N → X → ℝ)
    (hi : ∀ i j, Integrable (fun z => v i z * u j z) μ)
    (ho : ∀ i j, (∫ z, v i z * u j z ∂μ) = if i = j then 1 else 0) :
    ProjectionLaw μ (frame u v) N := by
  have eq (a b z : X) : frame u v a z * frame u v z b =
      ∑ i, ∑ j, (v i z * u j z) * (u i a * v j b) := by
    rw [frame,frame,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  refine ⟨integrable_finsetSum _ (fun i _ => (hi i i).congr (Filter.Eventually.of_forall fun z => mul_comm _ _)),?_,?_,?_⟩
  · unfold frame
    simp_rw [show ∀ i z, u i z * v i z = v i z * u i z from fun i z => mul_comm _ _]
    rw [integral_finsetSum _ (fun i _ => hi i i)]
    simp [ho]
  · intro a b
    simp_rw [eq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hi i j).mul_const _
  · intro a b
    simp_rw [eq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hi i j).mul_const _)]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => (hi i j).mul_const _)]
    simp [integral_mul_const,ho]

def evaluation (u : Fin N → X → ℝ) (x : Fin n → X) : Matrix (Fin n) (Fin N) ℝ :=
  Matrix.of fun i j => u j (x i)

lemma frame_minor (u v : Fin N → X → ℝ) (x : Fin n → X) :
    minor (frame u v) x = (evaluation u x * (evaluation v x)ᵀ).det := by
  unfold minor
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.mul_apply]; rfl

lemma frame_top (u v : Fin N → X → ℝ) (x : Fin N → X) :
    minor (frame u v) x = (evaluation u x).det * (evaluation v x).det := by
  rw [frame_minor,det_mul,det_transpose]

lemma frame_above (u v : Fin N → X → ℝ) (x : Fin n → X) (hn : N < n) :
    minor (frame u v) x = 0 := by
  rw [frame_minor]
  by_contra h
  have le := (rank_mul_le_left (evaluation u x) (evaluation v x)ᵀ).trans
    (evaluation u x).rank_le_card_width
  rw [rank_of_det_ne_zero h,Fintype.card_fin,Fintype.card_fin] at le
  exact hn.not_ge le

#print axioms frame_projection
#print axioms frame_top
#print axioms frame_above
end Extraction

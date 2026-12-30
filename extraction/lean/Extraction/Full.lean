import Extraction.Frame
import Extraction.MomentMatrix
import Extraction.ProjectionIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

noncomputable section
namespace Extraction
open MeasureTheory Matrix Finset
variable {N : ℕ}

def powers (i : Fin N) (t : ℝ) := t^i.val

def dual (w : ℝ → ℝ) (i : Fin N) (t : ℝ) :=
  ∑ j : Fin N, (gram (N := N) w)⁻¹ i j * (t^j.val * w t)

def kernel (N : ℕ) (w : ℝ → ℝ) := frame (powers (N := N)) (dual w)

/-- Dualize the monomials with the inverse moment matrix. A scalar
correlation kernel need not be symmetric. -/
theorem kernel_law (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hs : volume {t | 0 < w t} ≠ 0)
    (moment : ∀ i ≤ 2*(N-1), Integrable (fun z : ℝ => z^i * w z)) :
    ProjectionLaw volume (kernel N w) N := by
  have inv := nonsing_inv_mul (gram (N := N) w) (isUnit_iff_ne_zero.mpr (gram_ne w hw hs moment))
  have eq (i j : Fin N) (t : ℝ) : dual w i t * powers j t =
      ∑ k : Fin N, (gram (N := N) w)⁻¹ i k * monomialPair w k j t := by
    simp only [dual,powers,sum_mul,monomialPair,mul_assoc]
  apply frame_projection
  · intro i j
    simp_rw [eq]
    exact integrable_finsetSum _ fun k _ => (pair_int w moment k j).const_mul _
  · intro i j
    simp_rw [eq]
    rw [integral_finsetSum _ (fun k _ => (pair_int w moment k j).const_mul _)]
    simp_rw [integral_const_mul]
    change ((gram (N := N) w)⁻¹ * gram (N := N) w) i j = _
    rw [inv,Matrix.one_apply]

theorem full_density (w : ℝ → ℝ) (x : Fin N → ℝ) :
    minor (kernel N w) x = (gram (N := N) w).det⁻¹ * density w x := by
  let A := Matrix.of fun i j : Fin N => w (x i) * vandermonde x i j
  have a : evaluation powers x = vandermonde x := by
    ext i j
    simp [evaluation,powers,vandermonde_apply]
  have b : evaluation (dual (N := N) w) x = A * ((gram (N := N) w)⁻¹)ᵀ := by
    ext i j
    simp only [evaluation,dual,of_apply,Matrix.mul_apply,A,transpose_apply,vandermonde_apply]
    exact sum_congr rfl fun k _ => by ring
  have d : A.det = (∏ i, w (x i)) * (vandermonde x).det :=
    det_mul_column (fun i => w (x i)) (vandermonde x)
  rw [kernel,frame_top,a,b,det_mul,det_transpose,det_nonsing_inv,d,density]
  simp only [Ring.inverse_eq_inv]
  ring

theorem measurable_kernel (N : ℕ) (w : ℝ → ℝ) (hw : Measurable w) :
    Measurable (Function.uncurry (kernel N w)) ∧ Measurable (fun x => kernel N w x x) := by
  unfold Function.uncurry kernel frame powers dual
  constructor <;> fun_prop

#print axioms kernel_law
#print axioms full_density
#print axioms measurable_kernel
end Extraction

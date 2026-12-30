import Extraction.Envelope
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

noncomputable section
namespace Extraction
open MeasureTheory Matrix Finset Filter
variable {N : ℕ}

def monomialPair (w : ℝ → ℝ) (i j : Fin N) (t : ℝ) := t^i.val * w t * t^j.val

def gram (w : ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => ∫ t, monomialPair w i j t

lemma pair_int (w : ℝ → ℝ) (moment : ∀ i ≤ 2*(N-1), Integrable (fun z : ℝ => z^i * w z))
    (i j : Fin N) : Integrable (monomialPair w i j) := by
  apply (moment (i.val+j.val) (by omega)).congr
  exact Eventually.of_forall fun t => by simp only [monomialPair,pow_add]; ring

/-- A nonzero weight on a set of positive measure suffices. We take N
distinct points in the full-measure zero set of any putative null vector. -/
theorem gram_ne (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hs : volume {t | 0 < w t} ≠ 0)
    (moment : ∀ i ≤ 2*(N-1), Integrable (fun z : ℝ => z^i * w z)) :
    (gram (N := N) w).det ≠ 0 := by
  intro h
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let f (t : ℝ) := ∑ i : Fin N, t^i.val * v i
  have eq (t : ℝ) : f t ^ 2 * w t =
      ∑ i, ∑ j, monomialPair w i j t * v j * v i := by
    unfold f
    rw [sq,sum_mul,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun j _ => by unfold monomialPair; ring
  have hi (i j : Fin N) := ((pair_int w moment i j).mul_const (v j)).mul_const (v i)
  have int : Integrable (fun t => f t ^ 2 * w t) := by
    simp_rw [eq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
  have zero : (∫ t, f t ^ 2 * w t) = 0 := by
    simp_rw [eq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
    apply sum_eq_zero
    intro i _
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    simp_rw [integral_mul_const]
    rw [← sum_mul]
    change (gram w *ᵥ v) i * v i = 0
    rw [he]; simp
  have ae := (integral_eq_zero_iff_of_nonneg (fun t => mul_nonneg (sq_nonneg _) (hw t)) int).mp zero
  let S := {t | 0 < w t ∧ f t = 0}
  have inf : S.Infinite := by
    intro fin
    apply hs
    rw [← fin.measure_zero (μ := volume)]
    apply measure_congr
    filter_upwards [ae] with t ht
    change f t ^ 2 * w t = 0 at ht
    exact ⟨fun h => ⟨h,sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_right h.ne')⟩,
      fun h => h.1⟩
  let e := Set.Infinite.natEmbedding S inf
  let x (i : Fin N) : ℝ := e i.val
  have inj : Function.Injective x := fun _ _ h => Fin.ext (e.injective (Subtype.ext h))
  have g : vandermonde x *ᵥ v = 0 := by
    funext i
    simpa only [mulVec,dotProduct,vandermonde_apply,Pi.zero_apply,f,x] using (e i.val).property.2
  exact det_vandermonde_ne_zero_iff.mpr inj (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv,g⟩)

#print axioms gram_ne
end Extraction

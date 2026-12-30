import Extraction.Scale
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
namespace Extraction
open MeasureTheory Matrix Finset
variable {n : ℕ}

lemma endpoint_product (w : Fin n → ℝ) :
    (∏ i, ∏ j ∈ Ioi i, (w i * w j)) = ∏ i, w i ^ (n-1) := by
  simp only [prod_mul_distrib]
  have flip : (∏ i, ∏ j ∈ Ioi i, w j) = ∏ j, ∏ i ∈ Iio j, w j := by
    simp_rw [show ∀ i : Fin n, Ioi i = univ.filter (i < ·) by intro i; ext; simp,
      show ∀ j : Fin n, Iio j = univ.filter (· < j) by intro j; ext; simp,prod_filter]
    rw [prod_comm]
  rw [flip,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have union : Ioi i ∪ Iio i = univ.erase i := by
    ext j
    simp only [mem_union,mem_Ioi,mem_Iio,mem_erase,mem_univ,and_true,ne_iff_lt_or_gt]
    exact or_comm
  have dis : Disjoint (Ioi i) (Iio i) := disjoint_left.mpr fun j h g =>
    (not_lt_of_ge (mem_Ioi.mp h).le) (mem_Iio.mp g)
  rw [← prod_union dis,union,prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]

lemma vandermonde_bound (v : Fin n → ℝ) :
    |(vandermonde v).det| ≤ ∏ i, (1+|v i|)^(n-1) := by
  rw [det_vandermonde,← endpoint_product (fun i => 1+|v i|)]
  simp only [Finset.abs_prod]
  apply prod_le_prod₀
  · intro i _
    exact prod_nonneg fun j _ => abs_nonneg _
  intro i _
  refine prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => ?_
  exact (abs_sub _ _).trans (by nlinarith [mul_nonneg (abs_nonneg (v i)) (abs_nonneg (v j))])

def density (w : ℝ → ℝ) (v : Fin n → ℝ) := (vandermonde v).det^2 * ∏ i, w (v i)

theorem density_bound (w : ℝ → ℝ) (v : Fin n → ℝ) :
    ‖density w v‖ ≤ ∏ i, ((1+|v i|)^(2*(n-1)) * |w (v i)|) := by
  rw [density,Real.norm_eq_abs,abs_mul,abs_pow,Finset.abs_prod,prod_mul_distrib]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => abs_nonneg _)
  have g := pow_le_pow_left₀ (abs_nonneg _) (vandermonde_bound v) 2
  rw [← prod_pow] at g
  simpa only [← pow_mul,Nat.mul_comm] using g

theorem integrable_density (w : ℝ → ℝ) (hw : Measurable w)
    (moment : Integrable (fun x => (1+|x|)^(2*(n-1))*|w x|)) :
    Integrable (density (n := n) w) (Measure.pi (fun _ : Fin n => volume)) := by
  have g := Integrable.fintype_prod (ι := Fin n) (μ := fun _ => volume)
    (f := fun _ x => (1+|x|)^(2*(n-1))*|w x|) (fun _ => moment)
  apply g.mono'
  · unfold density
    simp_rw [det_vandermonde]
    fun_prop
  · exact Filter.Eventually.of_forall (density_bound w)

#print axioms integrable_density
end Extraction

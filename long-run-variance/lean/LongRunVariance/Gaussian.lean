import LongRunVariance.Cubic
import LongRunVariance.Tilt

noncomputable section
namespace LongRunVariance.Symbol
open Real Finset

def gaussianEdge (N L z h u : ℝ) :=
  exp (-N * curve ((z-h)/L) * (u/L)^2 / 2)

theorem gaussian_error {N L : ℝ} (hn : 0 ≤ N) (hl : 0 < L) (z h u : ℝ) :
    |residualEdge N L z h u - gaussianEdge N L z h u| ≤ 2*N*|u|^3/L^3 := by
  let x := (z-h)/L
  let y := (z-(h+u))/L
  have d : y-x = -(u/L) := by unfold x y; ring
  have g : -N * curve x * (u/L)^2 / 2 ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hn) (curve_range _).1) (sq_nonneg _)) (by norm_num)
  apply (exp_distance g (edge_taylor hn z h u).2).trans
  have e : logEdge N L z (h+u) - logEdge N L z h - edgeScore N L z h*u -
      -N * curve x * (u/L)^2 / 2 =
      -N * (potential y - potential x - score x*(y-x) - curve x*(y-x)^2/2) := by
    rw [d]
    unfold logEdge edgeScore x y
    ring
  rw [e,abs_mul,abs_neg,abs_of_nonneg hn]
  exact (mul_le_mul_of_nonneg_left (cubic x y) hn).trans_eq (by
    rw [d,abs_neg,abs_div,abs_of_pos hl]; ring)

variable {m : ℕ}

theorem tilt_product (a r w p : Fin m → ℝ) :
    (∏ i, w i * p i) =
    ∏ i, (w i * exp (tilt a i*r i)) * (p i * exp (- (a i * partialSums r i))) := by
  simp only [prod_mul_distrib,← Real.exp_sum,sum_neg_distrib,tilt_identity]
  rw [mul_mul_mul_comm,← exp_add,add_neg_cancel,exp_zero,mul_one]

#print axioms gaussian_error
#print axioms tilt_product
end LongRunVariance.Symbol

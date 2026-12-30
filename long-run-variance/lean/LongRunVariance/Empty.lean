import LongRunVariance.SingleCost

noncomputable section
namespace LongRunVariance.Symbol
open Real Finset

/-- All singleton records are included, even if they will subsequently
be charged as bad. Only the last one is needed outside the central range. -/
theorem empty_loss {n : ℕ} {N L R T τ M c C η Z K : ℝ} (s : ℝ) (z : Fin n → ℝ)
    (hp : 1 ≤ N) (hr : 0 < R) (hm : 0 ≤ M) (hc : 0 ≤ c) (hu : 0 ≤ C)
    (ht : T = 100000*R*N) (hl : L^2 = (n+1:ℝ)*T^2)
    (ha : τ = 1/(100*R)) (he : N = log (n+1:ℝ)) (hη : η = 1/((n+1:ℝ)*T^2))
    (small : 4*C*T^3 ≤ c*R^8)
    (good : ∀ i, |suffixScore N L z i| ≤ 2*τ) (W : Fin (n+1) → ℝ)
    (h : ∀ i, M*η*(c/T*exp (-|s|/T))*exp (suffixLog N L z s i) ≤ W i)
    (total : ∑ i, W i ≤ Z) (bound : -(C/R^8*exp (-|s|/(4*R))) ≤ K) :
    -(Z/4) ≤ M*K := by
  have np : 0 < N := by linarith
  have tp : 0 < T := by rw [ht]; positivity
  have ep : 0 ≤ η := by rw [hη]; positivity
  suffices M*C/R^8*exp (-|s|/(4*R)) ≤ Z/4 by
    apply (neg_le_neg this).trans
    convert mul_le_mul_of_nonneg_left bound hm using 1
    ring
  rcases le_total |s| T with hs|hs
  · have g := (singleton_near np.le hm hc tp ep s z good W h).trans total
    rw [show (n+1:ℝ)*η/T = 1/(1*T^3) by rw [hη]; field_simp] at g
    apply (singleton_budget hm hu zero_lt_one tp hr small _).trans (div_le_div_of_nonneg_right g (by norm_num))
    rw [one_mul]
    exact exp_le_exp.mpr (nearby_cost (by positivity) hp hr ht hl ha hs)
  · have pos (i) (_ : i ∈ univ) : 0 ≤ W i := le_trans (by positivity) (h i)
    have g := (h (Fin.last n)).trans ((single_le_sum pos (mem_univ _)).trans total)
    rw [last_suffix,exp_zero,mul_one,hη] at g
    have q := singleton_budget hm hu (by positivity : 0 < (n+1:ℝ)) tp hr small
      (distant_cost (by positivity) hp hr ht he hs)
    apply q.trans
    exact div_le_div_of_nonneg_right (by convert g using 1; field_simp) (by norm_num)

#print axioms empty_loss
end LongRunVariance.Symbol

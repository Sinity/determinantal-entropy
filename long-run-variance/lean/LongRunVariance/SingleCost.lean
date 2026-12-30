import LongRunVariance.Single

noncomputable section
namespace LongRunVariance.Symbol
open Real Finset

lemma nearby_cost {n N L T τ R s : ℝ} (hn : 0 < n) (hp : 1 ≤ N) (hr : 0 < R)
    (ht : T = 100000*R*N) (hl : L^2 = n*T^2) (hu : τ = 1/(100*R))
    (hs : |s| ≤ T) :
    -|s|/(4*R) ≤ -|s|/T - 2*τ*|s| - n*N*s^2/(2*L^2) := by
  have np : 0 < N := by linarith
  have tp : 0 < T := by rw [ht]; positivity
  have a : |s|/T ≤ |s|/(100000*R) := by
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (by rw [ht]; exact le_mul_of_one_le_right (by positivity) hp)
  have b : n*N*s^2/(2*L^2) ≤ |s|/(200000*R) := by
    rw [hl,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = 2*n*T*|s| *|s| := by rw [ht,← sq_abs s]; ring
      _ ≤ 2*n*T*|s| *T := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  rw [hu,neg_div,neg_div]
  have e : |s|/(100000*R)+2*(1/(100*R))*|s|+|s|/(200000*R) ≤ |s|/(4*R) := by
    field_simp
    linarith [abs_nonneg s]
  linarith

lemma distant_cost {n N T R s : ℝ} (hn : 0 < n) (hp : 1 ≤ N) (hr : 0 < R)
    (ht : T = 100000*R*N) (he : N = log n) (hs : T ≤ |s|) :
    n*exp (-|s|/(4*R)) ≤ exp (-|s|/T) := by
  have np : 0 < N := by linarith
  have tp : 0 < T := by rw [ht]; positivity
  have a : |s|/T ≤ |s|/(20*R) :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hp hr.le])
  have b : N ≤ |s|/(5*R) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  calc
    _ = exp (N + -|s|/(4*R)) := by rw [exp_add,he,exp_log hn]
    _ ≤ _ := exp_le_exp.mpr (by
      rw [neg_div,neg_div]
      linarith [show |s|/(20*R)+|s|/(5*R) = |s|/(4*R) by ring])

lemma singleton_budget {M C c n T R s Z : ℝ} (hm : 0 ≤ M) (hc : 0 ≤ C)
    (hn : 0 < n) (ht : 0 < T) (hr : 0 < R) (h : 4*C*T^3 ≤ c*R^8)
    (cost : n*exp (-|s|/(4*R)) ≤ exp Z) :
    M*C/R^8*exp (-|s|/(4*R)) ≤ M*(1/(n*T^3))*c*exp Z/4 := by
  have cp : 0 ≤ c := nonneg_of_mul_nonneg_left
    ((by positivity : 0 ≤ 4*C*T^3).trans h) (by positivity : 0 < R^8)
  calc
    _ ≤ M*(1/(n*T^3))*c*(n*exp (-|s|/(4*R)))/4 := by
      have g := mul_le_mul_of_nonneg_left h hm
      field_simp
      linarith
    _ ≤ _ := by gcongr

#print axioms nearby_cost
#print axioms distant_cost
#print axioms singleton_budget
end LongRunVariance.Symbol

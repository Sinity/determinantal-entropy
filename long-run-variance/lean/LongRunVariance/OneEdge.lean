import LongRunVariance.OneJump
import LongRunVariance.Single
import LongRunVariance.HalfBroad

noncomputable section
namespace LongRunVariance.Symbol
open Real Finset
variable {n : ℕ}

def halfEdge (N L : ℝ) (i : ℤ) := exp (logEdge N L ((i:ℝ)/2) 0)
def observed (s : Fin (n+1) → ℤ) (j : Fin n) : ℝ := (doubled (s j.castSucc) j.castSucc:ℝ)/2
def startWeight (η N L : ℝ) (s : Fin (n+1) → ℤ) :=
  (1-η)^(n+1) * ∏ j : Fin n, exp (logEdge N L (observed s j) 0)

lemma halfEdge_le {N : ℝ} (hn : 0 ≤ N) (L : ℝ) (i : ℤ) : halfEdge N L i ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn)
    (log_nonneg (one_le_cosh _)))

lemma suffix_identity (N L : ℝ) (s : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    (∏ j : Fin n, halfEdge N L (doubled (s j.castSucc) j.castSucc -
      (if i ≤ j.castSucc then ending s else 0))) =
      (∏ j, exp (logEdge N L (observed s j) 0)) *
        exp (suffixLog N L (observed s) ((ending s:ℝ)/2) i) := by
  rw [suffixLog,sum_filter,Real.exp_sum,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← exp_add]
  by_cases h : i ≤ j.castSucc
  · simp only [h,if_true,halfEdge,Int.cast_sub,sub_div,observed,logEdge,sub_zero]
    congr 1
    ring
  · simp [h,halfEdge,observed]

lemma singleton_lower {η T : ℝ} (he : 0 < η) (hu : η < 1) (ht : 1 ≤ T)
    (N L : ℝ) (s : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    startWeight η N L s * η * (smallC/T*exp (-|(ending s:ℝ)/2|/T)) *
      exp (suffixLog N L (observed s) ((ending s:ℝ)/2) i) ≤
      baseline η (halfBroad T) (halfEdge N L) s (singletonLabel i) := by
  have tp : 0 < T := by linarith
  have ep : 0 < 1-η := sub_pos.mpr hu
  have cp := smallC_pos
  have a : (1-η)^(n+1) ≤ (1-η)^n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have p : 0 ≤ ∏ j, exp (logEdge N L (observed s j) 0) := prod_nonneg fun _ _ => (exp_pos _).le
  rw [baseline_one,suffix_identity,startWeight]
  apply le_trans (b := (1-η)^n * (∏ j, exp (logEdge N L (observed s j) 0)) * η *
    halfBroad T (ending s) * exp (suffixLog N L (observed s) ((ending s:ℝ)/2) i))
  · have u := halfBroad_lower ht (ending s)
    gcongr
  · exact le_of_eq (by ring)

#print axioms singleton_lower
end LongRunVariance.Symbol

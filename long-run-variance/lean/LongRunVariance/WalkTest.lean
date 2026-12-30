import LongRunVariance.RunTail
import LongRunVariance.BroadReplace
import LongRunVariance.BroadLaw

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
variable {m n : ℕ}

def displacement (v : Fin m → ℤ) := ∑ i, v i

theorem weighted_endpoint (ls : Fin m → Layer) (h : ℤ → ℂ)
    (s : Summable (fun v => walk ls v * h (displacement v))) :
    HasSum (fun j => endpoint ls j*h j) (∑' v, walk ls v * h (displacement v)) := by
  have g := s.hasSum.tsum_fiberwise displacement
  have e (j : ℤ) : (∑' v : displacement ⁻¹' {j}, walk ls v.val*h (displacement v.val)) =
      endpoint ls j*h j := by
    rw [endpoint,propagate_eq,← tsum_mul_right]
    rw [tsum_subtype (displacement ⁻¹' {j}) (fun v => walk ls v*h (displacement v))]
    apply tsum_congr
    intro v
    by_cases q : displacement v = j
    · unfold displacement at q; simp [Set.indicator,toEnd,displacement,q]
    · unfold displacement at q; simp [Set.indicator,toEnd,displacement,q]
  simp_rw [e] at g
  exact g

lemma uniform_ratio (x : ℝ) (y : ℤ → ℤ → ℝ) (i j : ℤ) :
    |ratio x y i j| ≤ upper / smooth x := by
  rw [ratio,abs_of_pos (div_pos (smooth_pos _) (smooth_pos _))]
  apply div_le_div_of_nonneg_right _ (smooth_pos _).le
  exact (smooth_bounds _).2.trans (mul_le_of_le_one_left upper_pos.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))

#print axioms weighted_endpoint
end
end LongRunVariance.Symbol.Propagation

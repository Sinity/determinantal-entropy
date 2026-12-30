import LongRunVariance.Difference
import LongRunVariance.Grid

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma split_decay {R : ℝ} (hr : 0 < R) (u d : ℝ) :
    exp (-3*|u|/(4*R)) * exp (-3*|d-u|/(4*R)) ≤
      exp (-|d|/(4*R)) * exp (-|u|/(2*R)) := by
  rw [← exp_add,← exp_add,exp_le_exp]
  field_simp
  linarith [abs_sub_abs_le_abs_sub d u,abs_nonneg (d-u)]

theorem change_bound {C R D : ℝ} {a : ℤ → ℂ} (hr : 1 ≤ R) (hc : 0 ≤ C)
    (hd : 0 ≤ D) (strip : Strip a R C) (xs ys : List Layer)
    (hx : ∀ l ∈ xs, Built a R l) (hy : ∀ l ∈ ys, Built a R l)
    (l r : Layer) (hl : Built a R l) (eq : l.kernel = r.kernel)
    (delta : ∀ i, ‖l.diagonal i - r.diagonal i‖ ≤ D * |(i:ℝ)/2|^3) (j : ℤ) :
    ‖propagate (pointMass 0) (xs ++ l::ys) j - propagate (pointMass 0) (xs ++ r::ys) j‖ ≤
      C^(xs.length+1+ys.length) * D * exp (-|(j:ℝ)/2|/(4*R)) * (31104*R^4) := by
  have hp : 0 < R := by linarith
  have xb : ∀ q ∈ xs ++ [bare l], Built a R q := by
    intro q h
    rcases List.mem_append.mp h with e|e
    · exact hx _ e
    · obtain rfl := List.mem_singleton.mp e
      exact hl
  obtain ⟨B,hB,g⟩ := grid_sum hr
  let k := C^(xs.length+1+ys.length) * D * exp (-|(j:ℝ)/2|/(4*R))
  have kp : 0 ≤ k := by unfold k; positivity
  rw [difference hc xs ys (fun q h => strip_bound hp strip q (hx q h))
    (fun q h => strip_bound hp strip q (hy q h)) l r eq j]
  let f (i : ℤ) := propagate (pointMass 0) (xs ++ [bare l]) i * (l.diagonal i - r.diagonal i) *
    propagate (pointMass i) ys j
  have le (i : ℤ) : ‖f i‖ ≤ k * gridCost R i := by
    unfold f
    rw [norm_mul,norm_mul]
    have left := strip_entry hp hc strip _ xb i
    have right := entry_from hp hc strip ys hy i j
    rw [List.length_append,List.length_singleton] at left
    rw [Int.cast_sub,sub_div] at right
    apply (mul_le_mul (mul_le_mul left (delta i) (norm_nonneg _) (by positivity)) right
      (norm_nonneg _) (by positivity)).trans
    unfold k gridCost
    rw [pow_add C (xs.length+1) ys.length]
    have e := mul_le_mul_of_nonneg_left (split_decay hp ((i:ℝ)/2) ((j:ℝ)/2))
      (by positivity : 0 ≤ C^(xs.length+1)*C^ys.length*D*|(i:ℝ)/2|^3)
    linarith only [e]
  have s := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) le (g.mul_left k).summable
  exact (norm_tsum_le_tsum_norm s).trans ((s.tsum_le_tsum le (g.mul_left k).summable).trans
    ((g.mul_left k).tsum_eq.trans_le (mul_le_mul_of_nonneg_left hB kp)))

#print axioms change_bound
end
end LongRunVariance.Symbol.Propagation

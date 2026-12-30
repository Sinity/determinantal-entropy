import LongRunVariance.SideClass

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
open scoped Classical
variable {m : ℕ} {R N L C : ℝ} {u : ℤ} {z : Fin m → ℝ} {A : ℤ → ℝ}

theorem side_fiber (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (hc : 0 ≤ C) (strip : Strip (onOdd A) R C) (c : SideClass R N L u z) (f : ℤ → ℝ) :
    (∑' v : (classifySide hr N L u z) ⁻¹' {c},
      walkWeight A N L (padData z) u v.val * f (displacement (oddSteps v.val))) =
    c.scale hr hn hl le A * ∑' w : Fin c.remaining → ℤ,
      c.residual.term A w * f (c.offset + displacement (oddSteps w)) := by
  rw [_root_.tsum_subtype _ (fun v : Fin m → ℤ =>
    walkWeight A N L (padData z) u v * f (displacement (oddSteps v)))]
  cases c with
  | free g =>
    simp only [Set.indicator,Set.mem_preimage,Set.mem_singleton_iff,classifySide,dif_pos g,
      ite_true,SideClass.scale,SideClass.remaining,SideClass.residual,SideClass.offset,
      zero_add,Interior.term,side_walk,mul_assoc,tsum_mul_left]
  | fixed g p =>
    let out := chooseCuts (m := m) (by positivity : 0 < 1/(100*R)) (scoreAtLevel N L (padData z)) u
    change _ = cutValue A (pieces_controlled (z := padData z) hr hn hl le p.property) *
      ∑' w : Fin 0 → ℤ, (noSteps R N L).term A w * f (totalDelta p + displacement (oddSteps w))
    rw [no_steps,← cut_fiber_mass hr hn hc (by positivity) strip p _,fiberMass,
      _root_.tsum_subtype _ (walkWeight (m := m) A N L (padData z) u),← tsum_mul_right]
    apply tsum_congr
    intro v
    simp only [Set.indicator,Set.mem_preimage,Set.mem_singleton_iff,classifySide,dif_neg g,
      SideClass.fixed.injEq]
    by_cases h : out v = p
    · subst p
      simp only [out,totalDelta,choose_delta,ite_true]
    · simp only [out] at h
      simp only [if_neg h,zero_mul]

#print axioms side_fiber
end
end LongRunVariance.Symbol.Propagation

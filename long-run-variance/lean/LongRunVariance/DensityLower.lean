import LongRunVariance.DrawPower
import LongRunVariance.ArcWindow

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory Set
variable {a δ s : ℝ}

theorem density_lower (ha : 0 < a) (hd : 0 < δ) (hu : 4*δ ≤ a)
    (hp : δ ≤ π) (b : |s| ≤ 24*(a-3*δ)) :
    δ^47*(2*π) ≤ (densityWave a (turn s)).re := by
  by_contra! h
  let D := densityWave a
  let c := δ^47*(2*π)
  let S := outerArc s δ ∪ {x | c ≤ (D x).re}
  have closed : IsClosed S := (isCompact_Icc.image turn_continuous).isClosed.union
    (isClosed_le continuous_const (by fun_prop : Continuous (fun x => (D x).re)))
  have out : turn s ∉ S := fun q => q.elim (outside_window s hd) (not_le.mpr h)
  obtain ⟨f,u,v,w⟩ := exists_continuous_zero_one_of_isClosed closed
    (isClosed_singleton (x := turn s)) (Set.disjoint_singleton_right.mpr out)
  let g : Wave := ⟨fun y => (f y:ℂ),by fun_prop⟩
  have pos (x) : 0 ≤ (g x).re := (w x).1
  have e : ∀ x ∈ outerArc s δ, g x = 0 := by
    intro x hx
    change (f x:ℂ) = 0
    rw [show f x = 0 from u (.inl hx),Complex.ofReal_zero]
  have low := density_window ha g pos hd.le hu b
  rw [window_mean g s hp e,← mul_assoc,mean_real,mean_real] at low
  let q (x) := c*(g x).re - ((g*D) x).re
  have qc : Continuous q := by unfold q; fun_prop
  have qi : Integrable q AddCircle.haarAddCircle :=
    qc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have form (x) : q x = f x*(c-(D x).re) := by
    simp [q,g]; ring
  have qp : 0 ≤ q := by
    intro x
    rw [Pi.zero_apply,form]
    by_cases t : c ≤ (D x).re
    · rw [show f x = 0 from u (.inr t),zero_mul]
    exact mul_nonneg (w x).1 (sub_nonneg.mpr (le_of_not_ge t))
  have qx : q (turn s) ≠ 0 := by
    rw [form,show f (turn s) = 1 from v (mem_singleton _),one_mul]
    exact (sub_pos.mpr h).ne'
  have r := integral_pos_of_integrable_nonneg_ne_zero qc qi qp qx
  unfold q at r
  rw [integral_sub ((by fun_prop : Continuous (fun x => c*(g x).re)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((by fun_prop : Continuous (fun x => ((g*D) x).re)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),integral_const_mul] at r
  exact (not_lt.mpr low) (sub_pos.mp r)

#print axioms density_lower
end
end LongRunVariance.Symbol.Propagation

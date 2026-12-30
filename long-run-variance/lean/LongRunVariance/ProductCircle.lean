import LongRunVariance.ShiftEvaluation
import LongRunVariance.ProductResidual

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma angle_onto (x : Torus) : ∃ t : ℝ, angle t = x := by
  induction x using QuotientAddGroup.induction_on with
  | _ y =>
    refine ⟨y*(4*π),?_⟩
    rw [angle,mul_div_cancel_right₀ _ (by positivity : 4*π ≠ 0)]

theorem product_circle : ∃ D : ℝ, 0 ≤ D ∧ ∀ (n : ℕ) (R V : ℝ) (h : LineBound n R V),
    Even n → ∀ θ u : Fin n → ℝ, (∀ i, |θ i| ≤ 1/R) → (∀ i, |u i| ≤ 1/R) →
    ∀ E : Wave, (∀ t, E (angle t) = smoothError R (rescale R (shifts θ u)) t) →
    ‖productWave (stepMass h.scale.large n) θ u - (targetWave (1/24)+E)‖ ≤ D/R^8 := by
  obtain ⟨D,d,g⟩ := residual_bound
  refine ⟨D,d,?_⟩
  intro n R V h e θ u a b E eE
  have p := h.scale.rpos
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  obtain ⟨t,rfl⟩ := angle_onto x
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ioc (by positivity : 0 < 2*π) t (-π)
  have ht : |t-k • (2*π)| ≤ π := abs_le.mpr ⟨hk.1.le,by linarith [hk.2]⟩
  have q := g n R h.scale (shifts θ u) (shifts_box a b) _ ht
  rw [(product_period h.scale e _).sub_zsmul_eq,← base_complex,
    baseValue,(angleJet_period (by decide : 0 ≤ 46)).sub_zsmul_eq,
    (error_period R _).sub_zsmul_eq] at q
  rw [ContinuousMap.sub_apply,ContinuousMap.add_apply,product_evaluation h a,eE,← base_complex]
  exact q

#print axioms product_circle
end
end LongRunVariance.Symbol.Propagation

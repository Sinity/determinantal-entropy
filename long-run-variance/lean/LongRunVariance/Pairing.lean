import LongRunVariance.Translate

namespace LongRunVariance.Symbol.Propagation
noncomputable section

lemma step_delta (l : Layer) (i j : ℤ) :
    l.step (pointMass i) j = l.diagonal j * l.kernel (j-i) := by
  rw [Layer.step,convolve,tsum_eq_single (j-i)]
  · simp [pointMass]
  · intro k hk
    simp [pointMass,show j-k ≠ i by omega]

lemma step_expand (l : Layer) (v : ℤ → ℂ) (j : ℤ) :
    l.step v j = ∑' i, v i*l.step (pointMass i) j := by
  let e : ℤ ≃ ℤ := ⟨fun i => j-i,fun i => j-i,fun _ => by dsimp; omega,fun _ => by dsimp; omega⟩
  rw [Layer.step,convolve,← tsum_mul_left,← e.tsum_eq]
  apply tsum_congr
  intro i
  rw [step_delta]
  change l.diagonal j * (l.kernel (j-i) * v (j-(j-i))) = _
  rw [sub_sub_cancel]
  ring

lemma pair_fubini (l : Layer) {v : ℤ → ℂ} (hv : Summable v) {w : ℤ → ℂ}
    {B : ℝ} (hw : ∀ j, ‖w j‖ ≤ B) :
    (∑' j, l.step v j * w j) =
      ∑' i, v i * ∑' j, l.step (pointMass i) j * w j := by
  let f (i j : ℤ) := v i * l.step (pointMass i) j * w j
  let e (p : ℤ × ℤ) := (p.1,p.2-p.1)
  have he : Function.Injective e := by
    rintro ⟨i,j⟩ ⟨k,m⟩ h
    simp [e] at h
    obtain ⟨rfl,g⟩ := h
    simp_all
  have g := ((summable_mul_of_summable_norm hv.norm l.finite.norm).comp_injective he).norm.mul_right B
  have hf : Summable (Function.uncurry f) := by
    apply Summable.of_norm_bounded g
    rintro ⟨i,j⟩
    simp only [Function.uncurry,f,Function.comp_apply,e,step_delta,norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
      (l.contract j)) (norm_nonneg _)) (hw j) (norm_nonneg _) (by positivity)
  calc
    _ = ∑' j, ∑' i, f i j := by
      apply tsum_congr
      intro j
      rw [step_expand,← tsum_mul_right]
    _ = ∑' i, ∑' j, f i j := hf.tsum_comm
    _ = _ := by simp only [f,mul_assoc,tsum_mul_left]

#print axioms pair_fubini
end
end LongRunVariance.Symbol.Propagation

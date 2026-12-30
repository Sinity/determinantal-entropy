import LongRunVariance.TargetDeriv

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
open scoped ComplexConjugate

lemma atom_neg (a : ℝ) (j : ℤ) : atom a (-j) = conj (atom a j) := by
  simp only [atom,atomNum,atomDen,phase,map_div₀,map_sub,map_mul,map_one,Complex.conj_ofReal,
    map_intCast,Complex.conj_I,← Complex.exp_conj,Int.cast_neg,mul_neg,neg_mul]
  <;> simp [mul_neg,neg_mul]

lemma target_even (a : ℝ) (j : ℤ) : targetWeight a (-j) = targetWeight a j := by
  simp only [targetWeight,atomWeight,atom_neg,Complex.norm_conj]

lemma target_norm {a : ℝ} (ha : 0 < a) : ‖targetWave a‖ ≤ 1 := by
  rw [← (target_series ha).tsum_eq]
  apply tsum_of_norm_bounded (target_sum ha)
  intro j
  have g := atom_mass_pos ha
  have h : 0 ≤ targetWeight a j := by unfold targetWeight atomWeight; positivity
  rw [norm_smul,AddCircle.fourier_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]

set_option maxHeartbeats 800000 in
lemma target_eval {a : ℝ} (ha : 0 < a) (x : AddCircle (1:ℝ)) :
    HasSum (fun j => (targetWeight a j:ℂ)*AddCircle.fourier (2*j) x) (targetWave a x) := by
  simpa only [ContinuousMap.evalCLM_apply,ContinuousMap.smul_apply,smul_eq_mul] using (ContinuousMap.evalCLM ℂ x).hasSum (target_series ha)

lemma target_real {a : ℝ} (ha : 0 < a) (x : AddCircle (1:ℝ)) :
    conj (targetWave a x) = targetWave a x := by
  have g := (target_eval ha x).map (starRingEnd ℂ) Complex.continuous_conj
  refine g.unique (((Equiv.neg ℤ).hasSum_iff.mpr (target_eval ha x)).congr_fun ?_)
  intro j
  simp only [Function.comp_apply,Equiv.neg_apply,target_even,mul_neg,AddCircle.fourier_neg,
    map_mul,Complex.conj_ofReal]

lemma target_symmetric {a : ℝ} (ha : 0 < a) (x : AddCircle (1:ℝ)) :
    targetWave a (-x) = targetWave a x := by
  refine (target_eval ha (-x)).unique
    (((Equiv.neg ℤ).hasSum_iff.mpr (target_eval ha x)).congr_fun ?_)
  intro j
  simp only [Function.comp_apply,Equiv.neg_apply,target_even,mul_neg,AddCircle.fourier_apply,
    neg_smul,smul_neg]

#print axioms target_norm
#print axioms target_real
#print axioms target_symmetric
end
end LongRunVariance.Symbol.Propagation

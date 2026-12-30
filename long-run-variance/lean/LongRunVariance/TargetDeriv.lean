import LongRunVariance.Harmonics
import LongRunVariance.TargetWave

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def targetTerm (a : ℝ) (m : ℕ) (j : ℤ) := (targetWeight a j:ℂ)*frequencyMultiplier (2*j)^m
def targetJet (a : ℝ) (m : ℕ) := harmonics (fun j => 2*j) (targetTerm a m)

lemma target_start (a : ℝ) : targetJet a 0 = targetWave a := by
  simp [targetJet,harmonics,targetTerm,targetWave]

lemma target_moment {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : m ≤ 46) :
    Summable (targetTerm a m) := by
  apply Summable.of_norm
  have g := atom_mass_pos ha
  apply ((atom_moments a hm).mul_left ((4*π)^m/atomMass a)).congr
  intro j
  have d : ‖frequencyMultiplier (2*j)‖ = 4*π*|(j:ℝ)| := by
    simp only [frequencyMultiplier,norm_mul,Complex.norm_intCast,Int.cast_mul,Int.cast_ofNat,
      Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos pi_pos,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
    <;> ring
  have p : 0 ≤ targetWeight a j := by unfold targetWeight atomWeight; positivity
  rw [targetTerm,norm_mul,norm_pow,d,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p,
    targetWeight,mul_pow]
  ring

theorem target_derivatives {a : ℝ} (ha : 0 < a) (m : ℕ) (hm : m < 46) :
    WaveDeriv (targetJet a m) (targetJet a (m+1)) := by
  apply harmonic_deriv _ (target_moment ha hm.le) (target_moment ha hm)
  intro j
  rw [targetTerm,targetTerm,pow_succ,mul_assoc]

lemma target_zero {a : ℝ} (ha : 0 < a) : targetWave a 0 = 1 := by
  have h := (ContinuousMap.evalCLM ℂ (0 : AddCircle (1:ℝ))).hasSum (target_series ha)
  have e : HasSum (fun j => (targetWeight a j:ℂ)) 1 := by
    simpa using (Complex.hasSum_ofReal.mpr (target_sum ha))
  apply HasSum.unique _ e
  simpa using h

#print axioms target_derivatives
#print axioms target_zero
end
end LongRunVariance.Symbol.Propagation

import LongRunVariance.DifferenceTail
import LongRunVariance.AtomIntegral

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def tailConst (a : ℝ) := (exp a+1)^48*(4*π)^46/atomMass a

lemma tailConst_pos {a : ℝ} (ha : 0 < a) : 0 < tailConst a := by
  have g := atom_mass_pos ha
  unfold tailConst
  positivity

lemma jet_tail {a : ℝ} (ha : 0 < a) (j : ℤ) :
    ‖targetTerm a 46 j‖*|(j:ℝ)|^2 ≤ tailConst a := by
  by_cases hj : j = 0
  · simpa [hj] using (tailConst_pos ha).le
  have q : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  have b := (le_div_iff₀ (abs_pos.mpr q)).mp (atom_upper a hj)
  have g := atom_mass_pos ha
  have d : ‖frequencyMultiplier (2*j)‖ = 4*π*|(j:ℝ)| := by
    simp only [frequencyMultiplier,norm_mul,Complex.norm_intCast,Int.cast_mul,Int.cast_ofNat,
      Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos pi_pos,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
    <;> ring
  have p : 0 ≤ targetWeight a j := by unfold targetWeight atomWeight; positivity
  rw [targetTerm,norm_mul,norm_pow,d,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p,
    targetWeight,mul_pow]
  rw [atomWeight,tailConst]
  calc
    _ = (‖atom a j‖*|(j:ℝ)|)^48*(4*π)^46/atomMass a := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

lemma jet_sum {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasSum (fun j : ℤ => targetTerm a 46 j * phase (t*j)) (targetJet a 46 (angle t)) := by
  simp_rw [← even_phase]
  exact harmonic_sum (fun j => 2*j) (target_moment ha le_rfl) (t/(4*π))

#print axioms jet_tail
end
end LongRunVariance.Symbol.Propagation

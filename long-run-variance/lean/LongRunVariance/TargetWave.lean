import LongRunVariance.TargetMoment

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def targetWeight (a : ℝ) (j : ℤ) := atomWeight a j / atomMass a
def targetWave (a : ℝ) : Wave :=
  ∑' j : ℤ, (targetWeight a j:ℂ) • AddCircle.fourier (2*j)

lemma target_sum {a : ℝ} (ha : 0 < a) : HasSum (targetWeight a) 1 := by
  have h := (atom_sum a).hasSum.div_const (atomMass a)
  rwa [show (∑' j, atomWeight a j) / atomMass a = 1 from div_self (atom_mass_pos ha).ne'] at h

lemma target_series {a : ℝ} (ha : 0 < a) :
    HasSum (fun j : ℤ => (targetWeight a j:ℂ) • AddCircle.fourier (2*j)) (targetWave a) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simp only [norm_smul,AddCircle.fourier_norm,mul_one,Complex.norm_real]
  exact (target_sum ha).summable.norm

theorem target_coeff {a : ℝ} (ha : 0 < a) (j : ℤ) :
    coeff (2*j) (targetWave a) = (targetWeight a j:ℂ) := by
  have g := (coeff (2*j)).hasSum (target_series ha)
  have e (i : ℤ) : coeff (2*j) ((targetWeight a i:ℂ) • AddCircle.fourier (2*i)) =
      if i = j then (targetWeight a j:ℂ) else 0 := by
    rw [map_smul]
    change (targetWeight a i:ℂ) • AddCircle.fourierCoeff (T := (1:ℝ))
      (AddCircle.fourier (2*i)) (2*j) = _
    rw [AddCircle.fourierCoeff_fourier]
    by_cases h : i = j
    · subst i; simp
    · simp [h,Ne.symm h]
  simp_rw [e] at g
  exact g.unique (hasSum_ite_eq _ _)

def targetConstant (a : ℝ) := ((exp a-1)/2)^48/atomMass a

theorem target_positive {a : ℝ} (ha : 0 < a) :
    0 < targetConstant a ∧ PositiveTarget (targetConstant a) (targetWave a) := by
  have h := atom_mass_pos ha
  have g : 0 < (exp a-1)/2 := by have := one_lt_exp_iff.mpr ha; linarith
  refine ⟨by unfold targetConstant; positivity,?_⟩
  intro j
  rw [target_coeff ha,Complex.ofReal_re,targetWeight,targetConstant,div_right_comm]
  exact div_le_div_of_nonneg_right (atom_lower ha j) h.le

#print axioms target_positive
end
end LongRunVariance.Symbol.Propagation

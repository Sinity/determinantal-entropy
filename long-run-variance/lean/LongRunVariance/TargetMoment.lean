import LongRunVariance.TargetAtom

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def atomWeight (a : ℝ) (j : ℤ) := ‖atom a j‖^48

theorem atom_moments (a : ℝ) {m : ℕ} (hm : m ≤ 46) :
    Summable (fun j : ℤ => |(j:ℝ)|^m * atomWeight a j) := by
  let f (j : ℤ) := |(j:ℝ)|^m * atomWeight a j
  have sm := (Real.summable_one_div_int_pow (p := 48-m)).mpr (by omega)
  have single : Summable (fun j : ℤ => if j = 0 then f 0 else 0) :=
    (hasSum_ite_eq 0 (f 0)).summable
  apply Summable.of_nonneg_of_le (fun j => show 0 ≤ f j by unfold f atomWeight; positivity) _
    ((sm.abs.mul_left ((exp a+1)^48)).add single)
  intro j
  simp only [Pi.add_apply,abs_div,abs_one,abs_pow]
  by_cases e : j = 0
  · subst j
    rw [if_pos rfl]
    exact le_add_of_nonneg_left (by positivity)
  rw [if_neg e,add_zero]
  have h : (j:ℝ) ≠ 0 := by exact_mod_cast e
  have p := abs_pos.mpr h
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (atom_upper a e) 48)
    (pow_nonneg p.le m)).trans_eq
  rw [div_pow,← mul_div_assoc,mul_one_div,div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_right_comm,← pow_add,show m+(48-m) = 48 by omega,mul_comm]

lemma atom_sum (a : ℝ) : Summable (atomWeight a) := by
  simpa only [pow_zero,one_mul] using atom_moments a (m := 0) (by decide)

def atomMass (a : ℝ) := ∑' j, atomWeight a j

lemma atom_mass_pos {a : ℝ} (ha : 0 < a) : 0 < atomMass a := by
  have g : 0 < (exp a-1)/2 := by have := one_lt_exp_iff.mpr ha; linarith
  have h := freq_pos (2*0)
  exact (atom_sum a).tsum_pos (fun j => by unfold atomWeight; positivity) 0
    (lt_of_lt_of_le (by positivity) (atom_lower ha 0))

#print axioms atom_moments
#print axioms atom_mass_pos
end
end LongRunVariance.Symbol.Propagation

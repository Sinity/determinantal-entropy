import LongRunVariance.TargetAtom
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma atom_exp (x : ℝ) (j : ℤ) :
    (exp x:ℂ)*phase (-x*j) = Complex.exp (atomDen j*x) := by
  rw [phase,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  unfold atomDen
  push_cast
  ring

theorem atom_integral (a : ℝ) (j : ℤ) :
    (∫ x in (0:ℝ)..a, (exp x:ℂ)*phase (-x*j)) = atom a j := by
  have g : atomDen j ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (atom_den j).1)
  simp_rw [atom_exp]
  rw [integral_exp_mul_complex g,atom,atomNum,atom_exp,Complex.ofReal_zero,
    mul_zero,Complex.exp_zero]

def angle (t : ℝ) : AddCircle (1:ℝ) := ↑(t/(4*π))

lemma even_phase (j : ℤ) (t : ℝ) :
    AddCircle.fourier (2*j) (angle t) = phase (t*j) := by
  rw [angle,AddCircle.fourier_coe_apply,phase]
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  congr 1
  field_simp
  <;> ring

lemma atom_character (a : ℝ) (j : ℤ) :
    (∫ x in (0:ℝ)..a, (exp x:ℂ)*AddCircle.fourier (2*j) (angle (-x))) = atom a j := by
  simp_rw [even_phase]
  exact atom_integral a j

#print axioms atom_character
end
end LongRunVariance.Symbol.Propagation

import LongRunVariance.WaveJet
import Mathlib.Analysis.PSeries

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def atomDen (j : ℤ) := 1 - (j:ℂ)*Complex.I
def atomNum (a : ℝ) (j : ℤ) := (exp a:ℂ)*phase (-a*j) - 1
def atom (a : ℝ) (j : ℤ) := atomNum a j / atomDen j

lemma atom_den (j : ℤ) : 1 ≤ ‖atomDen j‖ ∧ |(j:ℝ)| ≤ ‖atomDen j‖ ∧
    ‖atomDen j‖ ≤ 2*freqSize (2*j) := by
  refine ⟨?_,?_,?_⟩
  · simpa [atomDen] using Complex.abs_re_le_norm (atomDen j)
  · simpa [atomDen] using Complex.abs_im_le_norm (atomDen j)
  · apply (norm_sub_le _ _).trans
    rw [norm_one,norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast]
    simp only [freqSize,Int.cast_mul,Int.cast_ofNat,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have a := abs_nonneg (j:ℝ)
    rcases le_total 1 (2*|(j:ℝ)|) with h|h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

lemma atom_num (a : ℝ) (j : ℤ) :
    exp a - 1 ≤ ‖atomNum a j‖ ∧ ‖atomNum a j‖ ≤ exp a + 1 := by
  have e : ‖(exp a:ℂ)*phase (-a*j)‖ = exp a := by
    rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact ⟨by simpa only [atomNum,e,norm_one] using norm_sub_norm_le ((exp a:ℂ)*phase (-a*j)) 1,
    by simpa only [atomNum,e,norm_one] using norm_sub_le ((exp a:ℂ)*phase (-a*j)) 1⟩

lemma atom_lower {a : ℝ} (ha : 0 < a) (j : ℤ) :
    ((exp a-1)/2)^48/(freqSize (2*j))^48 ≤ ‖atom a j‖^48 := by
  have p := freq_pos (2*j)
  have h := atom_den j
  rw [← div_pow,← div_mul_eq_div_div,atom,norm_div]
  have g : 0 < exp a - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ha)
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div₀ (norm_nonneg _) (atom_num a j).1 (by linarith [h.1]) h.2.2

lemma atom_upper (a : ℝ) {j : ℤ} (hj : j ≠ 0) : ‖atom a j‖ ≤ (exp a+1)/|(j:ℝ)| := by
  have h : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  rw [atom,norm_div]
  exact div_le_div₀ (by positivity) (atom_num a j).2 (abs_pos.mpr h) (atom_den j).2.1

#print axioms atom_lower
#print axioms atom_upper
end
end LongRunVariance.Symbol.Propagation

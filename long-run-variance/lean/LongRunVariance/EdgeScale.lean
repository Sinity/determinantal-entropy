import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace LongRunVariance.Symbol
open Real

/-- Halve the argument before summing. The same estimate controls the
second moment and the exponential moment without estimating the normalizer. -/
theorem cosh_half {x y N : ℝ} (hn : 1 ≤ N) (hy : |y| ≤ x/2) :
    (N*x^2/8) * cosh y ^ N ≤ cosh x ^ N ∧
    exp (N*(x/2)) * cosh y ^ N ≤ (2:ℝ)^N * cosh x ^ N := by
  have hx := (abs_nonneg y).trans hy
  have hp : 0 ≤ N := by linarith
  have hc : cosh y * cosh (x/2) ≤ cosh x := by
    have le := cosh_le_cosh.mpr (hy.trans (le_abs_self _))
    calc
      _ ≤ cosh (x/2) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right le (cosh_pos _).le
      _ ≤ cosh x := by
        have h := cosh_two_mul (x/2)
        rw [show 2*(x/2) = x by ring] at h
        linarith [sq_nonneg (sinh (x/2))]
  have hh := rpow_le_rpow (mul_nonneg (cosh_pos _).le (cosh_pos _).le) hc hp
  rw [Real.mul_rpow (cosh_pos _).le (cosh_pos _).le,mul_comm] at hh
  constructor
  · have s := self_le_sinh_iff.mpr (show 0 ≤ x/4 by linarith)
    have l := pow_le_pow_left₀ (by linarith : 0 ≤ x/4) s 2
    have h := cosh_two_mul (x/4)
    rw [show 2*(x/4) = x/2 by ring] at h
    have lb : 1+x^2/8 ≤ cosh (x/2) := by
      nlinarith [cosh_sq (x/4)]
    have b := one_add_mul_self_le_rpow_one_add (s := x^2/8) (by nlinarith) hn
    have r := rpow_le_rpow (by positivity) lb hp
    apply le_trans _ hh
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (cosh_pos _).le _)
    linarith
  · have le : exp (x/2) ≤ 2 * cosh (x/2) := by
      rw [Real.cosh_eq]
      linarith [exp_pos (-(x/2))]
    have h := rpow_le_rpow (exp_pos _).le le hp
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (cosh_pos _).le,← Real.exp_mul] at h
    rw [mul_comm N]
    exact (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (cosh_pos _).le _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (by positivity))

def halfIndex (i : ℤ) := if i < 0 then -((-i)/2) else i/2

lemma half_abs (i : ℤ) : 2*|halfIndex i| ≤ |i| := by
  unfold halfIndex
  simp only [abs_eq_max_neg]
  split <;> omega

def halfCode (i : ℤ) : Fin 3 × ℤ :=
  (⟨(i - 2*halfIndex i + 1).toNat,by unfold halfIndex;split <;> omega⟩,halfIndex i)

lemma half_injective : Function.Injective halfCode := by
  intro i j h
  have a := congrArg (fun z : Fin 3 × ℤ => z.1.val) h
  have b := congrArg Prod.snd h
  simp only [halfCode,halfIndex] at a b
  split_ifs at a b <;> omega

#print axioms cosh_half
#print axioms half_injective
end LongRunVariance.Symbol

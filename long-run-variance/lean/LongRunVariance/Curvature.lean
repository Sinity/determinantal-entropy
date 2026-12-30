import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace LongRunVariance.Symbol
open Real

def potential (x : ℝ) := log (cosh x)
def score (x : ℝ) := sinh x / cosh x
def curve (x : ℝ) := 1 / cosh x ^ 2

lemma potential_deriv (x : ℝ) : HasDerivAt potential (score x) x :=
  (hasDerivAt_cosh x).log (cosh_pos _).ne'

lemma score_deriv (x : ℝ) : HasDerivAt score (curve x) x := by
  convert (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne' using 1 <;> try rfl
  unfold curve
  rw [← sq,← sq,cosh_sq_sub_sinh_sq]

lemma curve_deriv (x : ℝ) : HasDerivAt curve (-2 * score x * curve x) x := by
  have hp := cosh_pos x
  convert (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_cosh x).pow 2) (show cosh x ^ 2 ≠ 0 from (pow_ne_zero _ hp.ne')) using 1 <;> try rfl
  unfold score curve
  norm_num
  field_simp
  <;> ring

lemma score_abs (x : ℝ) : |score x| ≤ 1 := by
  rw [score,abs_div,abs_of_pos (cosh_pos x),div_le_one (cosh_pos _)]
  exact (abs_sinh_lt_cosh x).le

lemma curve_range (x : ℝ) : 0 ≤ curve x ∧ curve x ≤ 1 := by
  have hp := cosh_pos x
  exact ⟨by unfold curve; positivity,(div_le_one (by positivity : 0 < cosh x^2)).mpr
    (one_le_pow₀ (one_le_cosh x))⟩

lemma curve_speed (x : ℝ) : |deriv curve x| ≤ 2 := by
  rw [(curve_deriv x).deriv,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg (curve_range x).1]
  exact (mul_le_of_le_one_right (by positivity) (curve_range x).2).trans
    (mul_le_of_le_one_right (by norm_num) (score_abs x))

lemma support_line {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x) (m : Monotone g)
    (x y : ℝ) : g x * (y-x) ≤ f y - f x := by
  have c : Continuous f := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  rcases lt_trichotomy x y with l|rfl|l
  · obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope f g l c.continuousOn (fun u _ => h u)
    exact (le_div_iff₀ (sub_pos.mpr l)).mp ((m hz.1.le).trans_eq e)
  · simp
  · obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope f g l c.continuousOn (fun u _ => h u)
    have a := (div_le_iff₀ (sub_pos.mpr l)).mp (e.symm.trans_le (m hz.2.le))
    linarith

theorem quadratic_bound (x y : ℝ) :
    0 ≤ potential y - potential x - score x * (y-x) ∧
    potential y - potential x - score x * (y-x) ≤ (y-x)^2/2 := by
  have l := support_line potential_deriv
    (monotone_of_hasDerivAt_nonneg score_deriv (fun z => (curve_range z).1)) x y
  have d (z : ℝ) : HasDerivAt (fun u => u^2/2-potential u) (z-score z) z := by
    convert (((hasDerivAt_id' z).pow 2).div_const 2).sub (potential_deriv z) using 1
    norm_num
  have e (z : ℝ) : HasDerivAt (fun u => u-score u) (1-curve z) z :=
    (hasDerivAt_id' z).sub (score_deriv z)
  have r := support_line d (monotone_of_hasDerivAt_nonneg e
    (fun z => sub_nonneg.mpr (curve_range z).2)) x y
  constructor <;> linarith

#print axioms quadratic_bound
#print axioms curve_speed
end LongRunVariance.Symbol

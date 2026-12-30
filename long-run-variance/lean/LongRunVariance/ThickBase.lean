import LongRunVariance.BaseSmooth
import LongRunVariance.JetWeight
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def thick (ε x : ℝ) := baseValue x + ε
def gauge (ε x : ℝ) := thick ε x ^ (((47:ℕ):ℝ)⁻¹)
def logBase (ε x : ℝ) := log (thick ε x)

lemma thick_pos {ε : ℝ} (h : 0 < ε) (x : ℝ) : 0 < thick ε x :=
  add_pos_of_nonneg_of_pos (base_range x).1 h

lemma gauge_pos {ε : ℝ} (h : 0 < ε) (x : ℝ) : 0 < gauge ε x :=
  Real.rpow_pos_of_pos (thick_pos h x) _

lemma gauge_pow {ε : ℝ} (h : 0 < ε) (x : ℝ) : gauge ε x ^ 47 = thick ε x :=
  Real.rpow_inv_natCast_pow (thick_pos h x).le (by norm_num)

lemma thick_smooth (ε : ℝ) : ContDiff ℝ 46 (thick ε) :=
  base_smooth.add contDiff_const

lemma logBase_smooth {ε : ℝ} (h : 0 < ε) : ContDiff ℝ 46 (logBase ε) :=
  (thick_smooth ε).log fun x => (thick_pos h x).ne'

lemma thick_deriv (ε : ℝ) : deriv (thick ε) = deriv baseValue := by
  ext x
  exact deriv_add_const (f := baseValue) (x := x) ε

lemma thick_weight {ε : ℝ} (h : 0 < ε) {m : ℕ} (hm : m < 46) (x : ℝ) :
    gauge ε x ^ (m+1) * |iteratedDeriv (m+1) (thick ε) x| ≤ weightConst * thick ε x := by
  have p := gauge_pos h x
  have q : baseValue x ≤ gauge ε x ^ 47 := by
    rw [gauge_pow h,thick]; linarith
  have b := jet_weight p x q hm
  have w : 1/(4*π) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [two_le_pi])
  rw [iteratedDeriv_succ',thick_deriv,← iteratedDeriv_succ',base_iter hm,baseJet,
    abs_mul,abs_pow,abs_of_pos (by positivity : 0 < 1/(4*π))]
  have e := (mul_le_of_le_one_left (abs_nonneg (angleJet (m+1) x).re)
    (pow_le_one₀ (n := m+1) (by positivity) w)).trans ((Complex.abs_re_le_norm _).trans b)
  apply (mul_le_mul_of_nonneg_left e (pow_nonneg p.le (m+1))).trans_eq
  rw [mul_left_comm,← pow_add,show m+1+(47-(m+1)) = 47 by omega,gauge_pow h]

#print axioms thick_weight
#print axioms logBase_smooth
end
end LongRunVariance.Symbol.Propagation

import FiveAction
import GapRealization

/-!
# The eleven-dimensional real model

In the integer coordinates, the stored rows are S² L and S w. The stored
operators are S T, U, Q = S R and X = S B. Neither the reset vector nor
the column of ones needs division. All identities below use the verified
integer equations, without a positivity assumption on matrix entries.
-/

noncomputable section
namespace HardCoreTransfer.DirectLift

open IntShift FiveLift

abbrev E := Fin 11 → ℝ
abbrev V := Fin 5 → ℝ

theorem scale_pos : (0 : ℝ) < S := Int.cast_pos.mpr IntShift.scale.2

private theorem reset (x : E) :
    lin T (lin T x) = row L x • vec r := by
  rw [← lin_mul11]
  funext i
  change row (mul11 T T i) x = row L x * (r i : ℝ)
  rw [funext (TT i), row_scale, mul_comm]

private theorem vanish (v : V) : lin Q (lin U v) = 0 := by
  rw [← lin_mul11, funext fun i => funext (QU i), lin_zero]

/-- Concrete transfer data in the certificate's coordinates. The model
contains just the linear identities and positivity of the density. -/
def model : Gap.Model E V where
  r := vec r
  e := vec e
  L := ((S : ℝ)⁻¹ * (S : ℝ)⁻¹) • row L
  w := (S : ℝ)⁻¹ • row w
  T := (S : ℝ)⁻¹ • lin T
  R := (S : ℝ)⁻¹ • lin Q
  U := lin U
  p := (p : ℝ) / S
  Tr := by
    have hr : lin T (vec r) = (S : ℝ) • vec r := by
      funext i
      rw [lin_apply, row11_vec, Tr, Int.cast_mul]
      rfl
    rw [LinearMap.smul_apply, hr, inv_smul_smul₀ scale_pos.ne']
  LT x := by
    simp only [LinearMap.smul_apply, map_smul, row11_lin, funext IntShift.LT,
      row_scale, smul_eq_mul, mul_assoc, inv_mul_cancel_left₀ scale_pos.ne']
  Lr := by
    rw [LinearMap.smul_apply, smul_eq_mul, row11_vec, Lr, Int.cast_mul,
      ← mul_inv, inv_mul_cancel₀ (mul_ne_zero scale_pos.ne' scale_pos.ne')]
  TT x := by
    simp only [LinearMap.smul_apply, map_smul, reset, smul_smul, smul_eq_mul, mul_assoc]
  RU v := by rw [LinearMap.smul_apply, vanish, smul_zero]
  Rr := by
    have hr : lin Q (vec r) = (S : ℝ) • vec e := by
      funext i
      rw [lin_apply, row11_vec, Qr, Int.cast_mul]
      rfl
    rw [LinearMap.smul_apply, hr, inv_smul_smul₀ scale_pos.ne']
  LU v := by
    simp only [LinearMap.smul_apply, smul_eq_mul, row11_lin, funext LU,
      row_scale, div_eq_mul_inv]
    ac_rfl
  we := by
    rw [LinearMap.smul_apply, smul_eq_mul, row5_vec, we, inv_mul_cancel₀ scale_pos.ne']
  pos := div_pos (Int.cast_pos.mpr IntShift.density.2.1) scale_pos

theorem Q_action (x : E) : lin Q x = (S : ℝ) • model.R x :=
  (smul_inv_smul₀ scale_pos.ne' (lin Q x)).symm

theorem X_action (x : E) : lin X x = (S : ℝ) • model.B x := by
  have ht : (S : ℝ) • model.T x = lin T x := smul_inv_smul₀ scale_pos.ne' _
  rw [funext fun i => funext (X_eq i), lin_sub, lin_mul5, Gap.Model.B,
    LinearMap.sub_apply, Gap.Model.H, LinearMap.comp_apply, smul_sub, ht,
    ← map_smul, ← Q_action]
  rfl

theorem density_eq : model.p = (361275780001 : ℝ) / 10^12 := by
  change (p : ℝ) / S = _
  rw [IntShift.density.1, IntShift.scale.1, Int.cast_pow, Int.cast_ofNat, Int.cast_ofNat]

/-- The extra unit at scale 10^12 makes the comparison strict. -/
theorem density_strict : (36127578 : ℝ) / 10^8 < model.p := by
  have ht : (0 : ℝ) < 10 := by exact_mod_cast (show (0 : ℕ) < 10 by decide)
  rw [density_eq, div_lt_div_iff₀ (pow_pos ht _) (pow_pos ht _)]
  exact_mod_cast (show (36127578 : ℕ) * 10^12 < 361275780001 * 10^8 by decide +kernel)

end HardCoreTransfer.DirectLift

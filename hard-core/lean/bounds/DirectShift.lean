import DirectModel
import ShiftIdentity
import PowerShift

/-!
# An order-30 identity on the eleven-dimensional space

Move from integer matrix entries to a linear identity on arbitrary real
columns. The common positive denominator is retained in the induction.
-/

noncomputable section
namespace HardCoreTransfer.DirectLift

open IntShift FiveLift ConeShift

theorem power_action (n : ℕ) (x : E) : lin (Xpow n) x = ((lin X)^[n]) x := by
  induction n with
  | zero =>
    funext i
    simp [Xpow, lin_apply, row_apply, ite_mul]
  | succ n ih =>
    rw [Xpow, lin_mul11, ih, Function.iterate_succ_apply']

private theorem powers_action (s : List ℕ) (x : E) :
    lin (fun i j => weightedP Xpow i j s) x =
      mix (fun j => ((lin X)^[j]) x) (s.map fun j => (j, (a j : ℝ))) := by
  induction s with
  | nil => exact lin_zero x
  | cons n s ih =>
    simp only [weightedP, lin_add, lin_scale, power_action, ih, List.map_cons, mix]

theorem shift_identity (x : E) :
    (d : ℝ) • (((lin X)^[30]) x) =
      mix (fun j => ((lin X)^[j]) x) (supportP.map fun j => (j, (a j : ℝ))) := by
  have eq := congrArg (fun A => lin A x) (funext fun i => funext (shift_Xpow i))
  rw [lin_scale, power_action, powers_action] at eq
  exact eq

def shift : PowerShift (lin X) 30 where
  d := IntShift.d
  terms := supportP.map fun j => (j, (a j : ℝ))
  pos := Int.cast_pos.mpr coeff_pos.1
  bounds := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
    exact ⟨support_lt j hj, Int.cast_nonneg (coeff_pos.2 j hj).le⟩
  identity := shift_identity

end HardCoreTransfer.DirectLift

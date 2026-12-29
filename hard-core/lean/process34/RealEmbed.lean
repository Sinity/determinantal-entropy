import Law
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order

/-! The ordered rational embedding for the finite certificate, with its exact real target. -/

namespace Finite28

/-- Use Mathlib's standard real cast with the ring and order instances of the checker. -/
noncomputable def realEmbed : Embed ℝ where
  q a := (a : ℝ)
  zero := Rat.cast_zero
  one := Rat.cast_one
  add := Rat.cast_add
  mul := Rat.cast_mul
  mono h := Rat.cast_le.mpr h
  neg h := Rat.cast_lt_zero.mpr h

theorem realEmbed_p : realEmbed.q p = (305026 : ℝ) / 843779 := by
  change ((305026 / 843779 : ℚ) : ℝ) = _
  rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]

#print axioms realEmbed
#print axioms realEmbed_p

end Finite28

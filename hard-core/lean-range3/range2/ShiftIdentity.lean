import ShiftPowers

/-! The table is used only up to index 30. Its entries are certified by a
one-step recurrence, including the step from 29 to 30. -/
namespace HardCoreTransfer.IntShift

theorem power_zero : ∀ i j, power 0 i j = if i = j then 1 else 0 := by decide +kernel

set_option maxHeartbeats 32000000 in
private theorem steps : ∀ n : Fin 30, ∀ i j,
    power (n.val + 1) i j = mul11 X (power n.val) i j := by decide +kernel

theorem power_succ (n : Nat) (hn : n < 30) :
    ∀ i j, power (n + 1) i j = mul11 X (power n) i j :=
  steps ⟨n, hn⟩

abbrev Square := Fin 11 → Fin 11 → Int

/-- Left multiplication by X, starting at I. -/
def Xpow : Nat → Square
  | 0 => fun i j => if i = j then 1 else 0
  | n+1 => mul11 X (Xpow n)

theorem power_eq (n : Nat) (hn : n ≤ 30) : power n = Xpow n := by
  induction n with
  | zero => exact funext fun i => funext (power_zero i)
  | succ n ih =>
    rw [Xpow, ← ih (Nat.le_of_succ_le hn)]
    exact funext fun i => funext (power_succ n hn i)

def supportP : List Nat := [0,2,3,4,5,12,13,14,20,21,25]

theorem coeff_pos : 0 < d ∧ ∀ i ∈ supportP, 0 < a i := by decide +kernel

theorem support_lt : ∀ i ∈ supportP, i < 30 := by decide +kernel

def weightedP (F : Nat → Square) (i j : Fin 11) : List Nat → Int
  | [] => 0
  | n :: ns => a n * F n i j + weightedP F i j ns

set_option maxHeartbeats 2000000 in
theorem shift : ∀ i j, d * power 30 i j =
    weightedP power i j supportP := by decide +kernel

theorem shift_Xpow (i j : Fin 11) : d * Xpow 30 i j =
    weightedP Xpow i j supportP := by
  have h := shift i j
  simp (disch := decide) only [supportP, weightedP, power_eq] at h
  exact h

end HardCoreTransfer.IntShift

import ShiftModel

/-! Comparison with the triple representation in the original coordinates.
C is S times the change of basis and back is S² times its inverse. -/
namespace HardCoreTransfer.IntShift

def delta {n : Nat} (i j : Fin n) : Int := if i = j then 1 else 0

def blocks (s : Int) (a b : Fin 5 → Int) : Fin 11 → Int :=
  pick11 s (a 0) (a 1) (a 2) (a 3) (a 4) (b 0) (b 1) (b 2) (b 3) (b 4)

def h (i : Fin 5) := p * w i

def C (i j : Fin 11) : Int :=
  if i = 0 then blocks (S*S) (fun k => -h k) (fun k => -h k) j
  else S * delta i j

def back (i j : Fin 11) : Int :=
  if i = 0 then L j else S*S * delta i j

def T₀ (i j : Fin 11) : Int :=
  blocks (delta 0 j) (fun _ => 0)
    (pick5 (delta 1 j) (delta 2 j) (delta 3 j) (delta 4 j) (delta 5 j)) i

/-- S² times the original injection. -/
def U₀ (i : Fin 11) (j : Fin 5) : Int :=
  blocks (h j) (fun k => S*S * delta k j) (fun _ => 0) i

/-- S² times the original return map. -/
def Q₀ (i : Fin 5) : Fin 11 → Int :=
  blocks (S*S) (fun k => -h k) (fun k => S * A i k - h k)

theorem complex_block : A 0 0 = -19000000000 ∧ A 2 2 = -19000000000 ∧
    A 0 2 = 38000000000 ∧ A 2 0 = -38000000000 := by decide +kernel
theorem C_back : ∀ i j, mul11 C back i j = S^3 * delta i j := by decide +kernel
theorem back_C : ∀ i j, mul11 back C i j = S^3 * delta i j := by decide +kernel
theorem C_r : ∀ i, C i 0 = S * r i := by decide +kernel
theorem L_C : ∀ j, dot11 L (fun i => C i j) = S^3 * delta 0 j := by decide +kernel
theorem T_C : ∀ i j, mul11 T C i j = S * mul11 C T₀ i j := by decide +kernel
theorem Q_C : ∀ i j, mul11 Q C i j = Q₀ i j := by decide +kernel
theorem C_U : ∀ i j, mul11 C U₀ i j = S^3 * U i j := by decide +kernel

end HardCoreTransfer.IntShift

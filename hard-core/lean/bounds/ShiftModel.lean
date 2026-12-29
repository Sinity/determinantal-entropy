import ShiftData

/-! The integer reset equations. Divide T, Q, X, w and p by S, and L by S².
The column r and the injection U are already in the new coordinates. -/
namespace HardCoreTransfer.IntShift

def e (_ : Fin 5) : Int := 1

def mul11 {m n : Nat} (A : Fin m → Fin 11 → Int) (B : Fin 11 → Fin n → Int)
    (i : Fin m) (j : Fin n) : Int := dot11 (A i) (fun k => B k j)

def mul5 {m n : Nat} (A : Fin m → Fin 5 → Int) (B : Fin 5 → Fin n → Int)
    (i : Fin m) (j : Fin n) : Int := dot5 (A i) (fun k => B k j)

theorem w_pos : ∀ i, 0 < w i := by decide +kernel
theorem we : dot5 w e = S := by decide +kernel
theorem Lr : dot11 L r = S * S := by decide +kernel
theorem Tr : ∀ i, dot11 (T i) r = S * r i := by decide +kernel
theorem LT : ∀ j, dot11 L (fun i => T i j) = S * L j := by decide +kernel
theorem TT : ∀ i j, mul11 T T i j = r i * L j := by decide +kernel
theorem QU : ∀ i j, mul11 Q U i j = 0 := by decide +kernel
theorem Qr : ∀ i, dot11 (Q i) r = S * e i := by decide +kernel
theorem LU : ∀ j, dot11 L (fun i => U i j) = p * w j := by decide +kernel
theorem X_eq : ∀ i j, X i j = T i j - mul5 U Q i j := by decide +kernel

end HardCoreTransfer.IntShift

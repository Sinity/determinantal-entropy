import Kernel

namespace Finite28
open Lean.Grind

/-- Inclusion probability. In the prefix, false is free and true is required.
The second argument of C is an exact word following the prefix. -/
def I {R : Type} (C : List Bool → List Bool → R) (v : List Bool) : R := C v []

/-- Mixed cylinder identities at all lengths. The density is I C [true]. -/
structure Law {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (C : List Bool → List Bool → R) : Prop where
  nonneg : ∀ v w, 0 ≤ C v w
  one : ∀ v w, C v (true :: w) = C (v ++ [true]) w
  split : ∀ v w, C v (false :: w) + C v (true :: w) = C (v ++ [false]) w
  norm : I C [] = 1
  initial : ∀ v, I C (false :: v) = I C v
  final : ∀ v, I C (v ++ [false]) = I C v
  adjacent : ∀ u v, I C (u ++ [true, true] ++ v) = 0
  gap : ∀ u v, I C (u ++ [false, false] ++ v) = I C u * I C v
  free : ∀ u v, I C (u ++ [true] ++ v) ≤ I C (u ++ [false] ++ v)

end Finite28

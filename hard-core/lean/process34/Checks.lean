import Exclusion

open Finite28 Lean.Grind

-- An independent caller supplies only the ordinary identities, at arbitrary
-- lengths. Check the target fraction without referring to p or the run sequence.
example {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (f : Embed R)
    (C : List Bool → List Bool → R)
    (nn : ∀ v w, 0 ≤ C v w)
    (one : ∀ v w, C v (true :: w) = C (v ++ [true]) w)
    (split : ∀ v w, C v (false :: w) + C v (true :: w) = C (v ++ [false]) w)
    (norm : C [] [] = 1)
    (left : ∀ v, C (false :: v) [] = C v [])
    (right : ∀ v, C (v ++ [false]) [] = C v [])
    (hc : ∀ u v, C (u ++ [true, true] ++ v) [] = 0)
    (gap : ∀ u v, C (u ++ [false, false] ++ v) [] = C u [] * C v [])
    (free : ∀ u v, C (u ++ [true] ++ v) [] ≤ C (u ++ [false] ++ v) [])
    (density : C [true] [] = f.q (305026 / 843779)) : False :=
  excludeLaw34 f (C := C) ⟨nn, one, split, norm, left, right, hc, gap, free⟩ density

-- The law alone has a model, including on the empty word.
private def vacant (v w : List Bool) : Rat :=
  if true ∈ v ∨ true ∈ w then 0 else 1

example : Law vacant := by
  constructor <;> intros <;> simp [vacant, I] <;> grind

private def resultOf (v : List Bool) : Option (Nat × Shape) :=
  (readPrefix v).map fun s => ((finish s).singles, (finish s).closed)

example : resultOf [] = some (0, []) := by decide +kernel
example : resultOf [false, false] = some (0, []) := by decide +kernel
example : resultOf [true] = some (1, []) := by decide +kernel
example : resultOf [false, true, false] = some (1, []) := by decide +kernel
example : resultOf [true, true, false, false, true] = none := by decide +kernel
example : resultOf [true, false, true] = some (0, [2]) := by decide +kernel
example : resultOf [true, false, false, true] = some (2, []) := by decide +kernel
set_option maxHeartbeats 4000000 in
example : resultOf [true, false, true, false, true, false, false,
    true, false, true, false, false, true, false, false,
    true, false, true, false] = some (1, [2, 2, 3]) := by cbv

#print Finite28.excludeLaw34
#print axioms Finite28.exclude34
#print axioms Finite28.excludeLaw34

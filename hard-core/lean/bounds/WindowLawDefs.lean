import Mathlib.Basic.Real.Basic

/-! # Finite window identities for a two-dependent hard-core law -/

namespace HardCoreTransfer

/-- A mask uses `none` for a free site and `some b` for a prescribed bit.
Two intervening free sites separate independent windows. -/
structure WindowLaw (W : List (Option Bool) → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ W a
  empty : W [] = 1
  left : ∀ a, W (none :: a) = W a
  right : ∀ a, W (a ++ [none]) = W a
  split : ∀ a b, W (a ++ none :: b) =
    W (a ++ some false :: b) + W (a ++ some true :: b)
  exclusion : W [some true, some true] = 0
  gap : ∀ a b, W (a ++ none :: none :: b) = W a * W b

end HardCoreTransfer

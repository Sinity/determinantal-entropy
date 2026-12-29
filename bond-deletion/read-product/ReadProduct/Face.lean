import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic

namespace ReadProduct

/-- On each nontrivial positive box choose one varying coordinate. A single
antitone function bounds its derivative from below on the low face and from
above on the high face. No differentiability at zero coordinates is required. -/
def FaceTest {ι : Type} [DecidableEq ι] (H : (ι → ℝ) → ℝ) : Prop :=
  ∀ a b : ι → ℝ, (∀ j, 0 < a j) → a ≤ b → b ≤ 1 → a ≠ b →
    ∃ (i : ι) (D g : (ι → ℝ) → ℝ),
      a i < b i ∧ AntitoneOn D (Set.Icc a b) ∧
      ∀ x ∈ Set.Icc a b,
        HasDerivAt (fun s : ℝ => H (Function.update x i (x i + s))) (g x) 0 ∧
        (x i = a i → D x ≤ g x) ∧ (x i = b i → g x ≤ D x)

end ReadProduct

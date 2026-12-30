import LongRunVariance.CutFiber

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Finset
variable {τ : ℝ} {a : ℤ → ℕ → ℝ} {m : ℕ} {u : ℤ}

abbrev Cuts (τ : ℝ) (a : ℤ → ℕ → ℝ) (m : ℕ) (u : ℤ) :=
  {ps : List Piece // Traversal τ a 0 m u ps}

def chooseCuts (ht : 0 < τ) (a : ℤ → ℕ → ℝ) (u : ℤ) (v : Fin m → ℤ) : Cuts τ a m u :=
  ⟨(unique_cut ht a u v).exists.choose,(unique_cut ht a u v).exists.choose_spec.1⟩

lemma choose_iff (ht : 0 < τ) (v : Fin m → ℤ) (p : Cuts τ a m u) :
    chooseCuts ht a u v = p ↔ ∀ q ∈ p.val, follows (pathAt u v) q := by
  constructor
  · rintro rfl
    exact (unique_cut ht a u v).exists.choose_spec.2
  · intro h
    exact Subtype.ext ((unique_cut ht a u v).unique (unique_cut ht a u v).exists.choose_spec
      ⟨p.property,h⟩)

theorem choose_delta (ht : 0 < τ) (a : ℤ → ℕ → ℝ) (u : ℤ) (v : Fin m → ℤ) :
    ((chooseCuts ht a u v).val.map Piece.delta).sum = displacement (oddSteps v) := by
  obtain ⟨ps,g,b,e⟩ := cut_path ht a (pathAt u v) 0 m
  rw [path_zero] at g
  have p := (choose_iff ht v (⟨ps,g⟩ : Cuts τ a m u)).mpr b
  rw [p]
  simpa only [zero_add,path_zero,path_end,add_sub_cancel_left] using e

#print axioms choose_delta
end
end LongRunVariance.Symbol.Propagation

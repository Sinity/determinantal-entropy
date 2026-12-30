import LongRunVariance.Stable

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
variable {m : ℕ} {a : ℤ → ℂ} {B R C N L : ℝ}

lemma ofFn_rel {α γ : Type} {r : α → γ → Prop} (f : Fin m → α) (g : Fin m → γ)
    (h : ∀ i, r (f i) (g i)) : List.Forall₂ r (List.ofFn f) (List.ofFn g) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact .cons (h 0) (ih _ _ (fun i => h i.succ))

end
end LongRunVariance.Symbol.Propagation

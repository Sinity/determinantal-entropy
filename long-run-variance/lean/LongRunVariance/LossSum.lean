import LongRunVariance.LossIndex
import LongRunVariance.ActualMain

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
open scoped Classical
variable {n : ℕ} {R N L T C : ℝ} {A : ℤ → ℝ}

lemma empty_total (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (hc : 0 ≤ C) (ha : Summable A) (strip : Strip (onOdd A) R C)
    (η : ℝ) (s : Fin (n+1) → ℤ) (b : ℤ → ℝ) :
    emptyWeight η A b (rawEdge N L) s =
      (if EmptyGood R N L s then emptyWeight η A b (rawEdge N L) s else 0) +
        ∑' p, emptyValue hr hn hl le A η s p := by
  let f (p : EmptyCuts s N L (1/(100*R))) :=
    (1-η)^(n+1)*cutValue A (pieces_controlled (z := padData (observed s)) hr hn hl le p.property)
  let S := {p : EmptyCuts s N L (1/(100*R)) | ¬ EmptyGood R N L s ∧ totalDelta p = ending s}
  have e : (∑' p, emptyValue hr hn hl le A η s p) = ∑' p, S.indicator f p :=
    tsum_subtype S f
  rw [e]
  by_cases g : EmptyGood R N L s
  · simp [g,S]
  rw [if_neg g,zero_add,← (empty_partition hr hn hl le hc ha strip η s b).tsum_eq]
  apply tsum_congr
  intro p
  by_cases q : totalDelta p = ending s <;> simp [Set.indicator,S,f,g,q]

lemma loss_summable {X Y : Type} {W : Y → ℝ} {Z : ℝ} {f : X → ℝ} (t : 2 ≤ n)
    (hw : HasSum W Z) (pos : ∀ i, 0 ≤ W i) (h : Charged n W f) : Summable f := by
  obtain ⟨code,inj,b⟩ := h
  have a : 2 ≤ (n:ℝ) := by exact_mod_cast t
  have l := Real.log_pos (by linarith : 1 < (n:ℝ))
  exact (charge_total hw pos (by positivity) (by positivity) (small_cost a) code inj f b).1

#print axioms empty_total
end
end LongRunVariance.Symbol.Propagation

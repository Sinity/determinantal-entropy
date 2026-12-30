import LongRunVariance.EmptyPlacement

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
open scoped Classical
variable {n : ℕ} {R N L : ℝ} {s : Fin (n+1) → ℤ}

lemma empty_mem (hr : 0 < R) (T : ℝ) (p : EmptyIndex R N L s) (i : Fin (n+1)) :
    i ∈ jumps (emptyAssign hr T p).label.1.val ↔
      i = Fin.last n ∨ ∃ q ∈ p.val.val, startSlot n q = i := by
  change i ∈ jumps (extendMask (emptySource n) (emptySlots p)) ↔ _
  rw [mem_extend]
  simp [emptySource,jumps,emptySlots]

theorem empty_height (hr : 0 < R) (T : ℝ) (p : EmptyIndex R N L s) (i : Fin n) :
    let y := (emptyAssign hr T p).label
    (plateau y.1.val s y.2 i.castSucc:ℝ)/2 = virtualPath T p (i.val+1) := by
  intro y
  have t := p.val.property
  obtain ⟨q,hq,lo,hi⟩ := t.cover i.val (by omega) (by omega)
  let j := startSlot n q
  have ej : j.val = q.start := min_eq_left (by omega)
  have a : j ≤ i.castSucc := by change j.val ≤ i.val; omega
  have g : j ∈ jumps y.1.val := (empty_mem hr T p _).mpr (.inr ⟨q,hq,rfl⟩)
  have late : later y.1.val j := ⟨Fin.last n,(empty_mem hr T p _).mpr (.inl rfl),
    show j.val < n by omega⟩
  have b : ∀ k ∈ jumps y.1.val, k ≤ i.castSucc → k ≤ j := by
    intro k hk h
    change k.val ≤ i.val at h
    rcases (empty_mem hr T p k).mp hk with rfl|⟨r,hr',rfl⟩
    · simp at h
      omega
    change min r.start n ≤ i.val at h
    change min r.start n ≤ j.val
    rcases t.disjoint hq hr' with rfl|e|e <;> omega
  rw [plateau_same a b s y.2,virtualPath,t.at_eq hq lo hi]
  have e : plateau y.1.val s y.2 j = doubled (align j (emptyPropose T p j)) j :=
    inserted_level (emptySource n) (emptySlots p) (emptyAssign hr T p).nonempty
      (fun k => align k (emptyPropose T p k)) s j g (.inl (by simp [emptySource,jumps])) late
  rw [e,emptyPropose,ej,t.at_eq hq le_rfl (by omega)]
  rfl

#print axioms empty_height
end
end LongRunVariance.Symbol.Propagation

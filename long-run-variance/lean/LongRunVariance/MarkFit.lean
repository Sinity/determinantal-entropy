import LongRunVariance.Unmarked
import LongRunVariance.Fitted

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {R N L T : ℝ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}

lemma realize_view {m : ℕ} {u : ℤ} {z : Fin m → ℝ} (f : Fin m → ℝ)
    (c : SideClass R N L u z) (away : c.pieces = [] → ∀ i, f i = (u:ℝ)/2)
    (inside : ∀ q ∈ c.pieces, ∃ l : Fin (n+1), ∀ i : Fin m,
      q.start ≤ i.val → i.val < q.start+q.len →
      f i = aligned l (pieceProposal N L T (1/(100*R)) (padData z) q)) :
    c.Realized n T (view u f) := by
  cases c with
  | free g =>
    intro i hi
    rw [view,dif_pos hi]
    exact away rfl _
  | fixed g ps =>
    intro q hq
    obtain ⟨l,e⟩ := inside q hq
    refine ⟨l,?_⟩
    intro k hk
    have a := (ps.property.range_bound _ hq).2
    have b : q.start+k < m := by omega
    rw [view,dif_pos b]
    exact e _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hk _)

theorem marked_fits (hr : 0 < R) (T : ℝ) (p : Grouping R N L s r)
    (ne : (marks T p).Nonempty) : Fits T p (marked T p ne) := by
  intro j
  let y := marked T p ne
  constructor
  · apply realize_view _ _ (unmarked_front hr T p ne j)
    intro q hq
    refine ⟨frontMark j q,?_⟩
    intro i a b
    have e := (front_mark hr p j hq).1
    have g := front_rank j i
    have size := front_size j
    unfold frontBase at e
    have c : frontMark j q ≤ (forward j i).val := by omega
    have d : ∀ k ∈ jumps y.1.val, k ≤ (forward j i).val → k ≤ frontMark j q :=
      fun k hk h => front_isolated hr T p j hq hk (by omega)
    have v := plateau_same c d s y.2
    change atHeight s y _ = _
    rw [atHeight,v]
    exact front_height_mark hr T p ne j hq
  · apply realize_view _ _ (unmarked_back hr T p ne j)
    intro q hq
    refine ⟨backMark j q,?_⟩
    intro i a b
    obtain ⟨last,_,e⟩ := back_mark hr p j hq
    have g := back_rank j i
    have size := back_size j last
    have c : backMark j q ≤ prevSlot (reverseOrder j i).val := by
      simp only [prevSlot,Fin.le_def]; omega
    have d : ∀ k ∈ jumps y.1.val, k ≤ prevSlot (reverseOrder j i).val → k ≤ backMark j q := by
      intro k hk h
      simp only [prevSlot,Fin.le_def] at h
      exact back_isolated hr T p j hq hk (by omega)
    have v := plateau_same c d s y.2
    change atHeight s y _ = _
    rw [atHeight,v]
    exact back_height_mark hr T p ne j hq

theorem fitted_all (hr : 0 < R) (N L T : ℝ) (s : Fin (n+1) → ℤ) :
    Fitted hr N L T s := by
  intro i
  have ne := marks_nonempty hr T i.2 i.1.property
  exact ⟨⟨marks T i.2,ne,marks_card hr T i.2,lookup T i.2⟩,marked_fits hr T i.2 ne⟩

#print axioms fitted_all
end
end LongRunVariance.Symbol.Propagation

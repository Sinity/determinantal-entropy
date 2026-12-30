import LongRunVariance.SlotPlace
import LongRunVariance.PieceOrder

namespace LongRunVariance.Symbol.Propagation.SideClass
noncomputable section
variable {m : ℕ} {R N L : ℝ} {u : ℤ} {z : Fin m → ℝ} {p q : Piece}

lemma bounds (hr : 0 < R) (c : SideClass R N L u z) (hp : p ∈ c.pieces) :
    0 < p.len ∧ p.start+p.len ≤ m := by
  cases c with
  | free => simp [pieces] at hp
  | fixed g ps =>
    exact ⟨ps.property.positive (by positivity) p hp,by
      simpa only [zero_add] using (ps.property.range_bound _ hp).2⟩

lemma unique (c : SideClass R N L u z) (hp : p ∈ c.pieces) (hq : q ∈ c.pieces)
    {k : ℕ} (a : p.start ≤ k) (b : k < p.start+p.len)
    (d : q.start ≤ k) (e : k < q.start+q.len) : p = q := by
  cases c with
  | free => simp [pieces] at hp
  | fixed g ps => exact ps.property.unique_at hp hq a b d e

lemma pieces_empty (hr : 0 < R) (c : SideClass R N L u z) :
    c.pieces = [] ↔ SideGood R N L u z := by
  cases c with
  | free g => simp [pieces,g]
  | fixed g ps =>
    have t := (ps.property.count (by positivity) (fixed_bad hr g)).1
    have e : ps.val ≠ [] := by
      intro h
      rw [h] at t
      simp [activeCount] at t
    simp [pieces,g,e]

#print axioms pieces_empty
end
end LongRunVariance.Symbol.Propagation.SideClass

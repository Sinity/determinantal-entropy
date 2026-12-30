import LongRunVariance.GapChange

namespace LongRunVariance.Symbol
noncomputable section
open Real Finset
variable {n : ℕ} {J : Mask n}

lemma change_eq (s : Fin (n+1) → ℤ) (r : Levels J) (y : Label n) (i : Fin (n+1)) :
    changeLength ⟨J,r⟩ y (rise J s r) (rise y.1.val s y.2) i =
      halfDistance (rise y.1.val s y.2 i - rise J s r i) := by
  simp only [changeLength]
  by_cases a : J i = true
  · rw [if_pos a,halfDistance,halfDistance,← neg_sub (rise y.1.val s y.2 i) (rise J s r i),
      Int.cast_neg,neg_div,abs_neg]
  have f : i ∉ jumps J := by simp [jumps,a]
  rw [if_neg a,rise_free J s r f,sub_zero]
  split
  · rfl
  · rename_i h
    rw [rise_free _ s y.2 (show i ∉ jumps y.1.val by simp [jumps,h])]
    simp [halfDistance]

theorem Gap.length (g : Gap J) (r : Levels J) (z : ℤ) (s : Fin (n+1) → ℤ) :
    let y := g.image r z
    (∑ i, changeLength ⟨J,r⟩ y (rise J s r) (rise y.1.val s y.2) i) =
      2*halfDistance (g.shift r z s) := by
  intro y
  have e (i) : changeLength ⟨J,r⟩ y (rise J s r) (rise y.1.val s y.2) i =
      (if i = g.a then halfDistance (g.shift r z s) else 0) +
      (if i = g.b then halfDistance (g.shift r z s) else 0) := by
    unfold y
    rw [change_eq,g.rise_change]
    have := g.lt
    split_ifs <;> first | omega | simp [halfDistance,neg_div]
  simp_rw [e]
  rw [sum_add_distrib]
  simp [two_mul]

#print axioms Gap.length
end
end LongRunVariance.Symbol

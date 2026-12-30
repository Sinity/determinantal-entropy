import LongRunVariance.Diagonal

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def Nearby (a : ℤ → ℂ) (R D : ℝ) (l r : Layer) :=
  Built a R l ∧ l.kernel = r.kernel ∧ ∀ i, ‖l.diagonal i - r.diagonal i‖ ≤ D * |(i:ℝ)/2|^3

lemma built_left {a : ℤ → ℂ} {R D : ℝ} {ls rs : List Layer}
    (h : List.Forall₂ (Nearby a R D) ls rs) : ∀ l ∈ ls, Built a R l := by
  induction h with
  | nil => simp
  | cons g _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|e
    · exact g.1
    · exact ih _ e

theorem telescope {C R D : ℝ} {a : ℤ → ℂ} (hr : 1 ≤ R) (hc : 0 ≤ C)
    (hd : 0 ≤ D) (strip : Strip a R C) (xs ls rs : List Layer)
    (hx : ∀ l ∈ xs, Built a R l) (h : List.Forall₂ (Nearby a R D) ls rs) (j : ℤ) :
    ‖propagate (pointMass 0) (xs ++ ls) j - propagate (pointMass 0) (xs ++ rs) j‖ ≤
      ls.length * (C^(xs.length+ls.length) * D * exp (-|(j:ℝ)/2|/(4*R)) * (31104*R^4)) := by
  induction h generalizing xs with
  | nil => simp
  | @cons l r ls rs g e ih =>
    have hxr : ∀ q ∈ xs ++ [r], Built a R q := by
      intro q hq
      rcases List.mem_append.mp hq with le|le
      · exact hx _ le
      · obtain rfl := List.mem_singleton.mp le
        obtain ⟨θ,t,a⟩ := g.1
        exact ⟨θ,t,g.2.1.symm.trans a⟩
    have one := change_bound hr hc hd strip xs ls hx (built_left e) l r g.1 g.2.1 g.2.2 j
    have tail := ih (xs ++ [r]) hxr
    simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at tail
    apply (norm_sub_le_norm_sub_add_norm_sub _ (propagate (pointMass 0) (xs ++ r::ls) j) _).trans
    apply (add_le_add one tail).trans_eq
    rw [List.length_cons,Nat.cast_succ,show xs.length+1+ls.length = xs.length+(ls.length+1) by omega]
    ring

#print axioms telescope
end
end LongRunVariance.Symbol.Propagation

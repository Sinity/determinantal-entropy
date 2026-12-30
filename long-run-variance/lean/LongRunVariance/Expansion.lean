import LongRunVariance.Pairing

namespace LongRunVariance.Symbol.Propagation
noncomputable section

theorem entry_expansion {C : ℝ} (hc : 0 ≤ C) (ls : List Layer)
    (h : ∀ l ∈ ls, ∀ t, ‖series l.kernel t‖ ≤ C)
    {v : ℤ → ℂ} (hv : Summable v) (j : ℤ) :
    propagate v ls j = ∑' i, v i * propagate (pointMass i) ls j := by
  induction ls generalizing v with
  | nil =>
    simp only [propagate]
    rw [tsum_eq_single j]
    · simp [pointMass]
    · intro i hi
      simp [pointMass,Ne.symm hi]
  | cons l ls ih =>
    have g : ∀ r ∈ ls, ∀ t, ‖series r.kernel t‖ ≤ C := fun r hr => h r (by simp [hr])
    rw [propagate,ih g (l.step_sum hv)]
    rw [pair_fubini l hv (w := fun i => propagate (pointMass i) ls j)
      (fun i => entry_bound hc ls g i j)]
    apply tsum_congr
    intro i
    rw [propagate,ih g (l.step_sum (show Summable (pointMass i) from (hasSum_ite_eq _ _).summable))]

lemma strip_bound {R C : ℝ} {a : ℤ → ℂ} (hr : 0 < R)
    (strip : Strip a R C) (l : Layer) (h : Built a R l) : ∀ t, ‖series l.kernel t‖ ≤ C := by
  obtain ⟨θ,u,e⟩ := h
  rw [e]
  apply (strip θ _).2
  exact u.trans (by field_simp <;> norm_num)

#print axioms entry_expansion
end
end LongRunVariance.Symbol.Propagation

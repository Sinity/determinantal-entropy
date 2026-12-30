import LongRunVariance.LayerRel

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
variable {m : ℕ} {a : ℤ → ℂ} {B R C N L : ℝ}

lemma untilt_lower {x B E y : ℝ} (g : -B-E ≤ exp x*y) :
    -(B+E)*exp (-x) ≤ y := by
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm y]
  linarith

set_option maxHeartbeats 1300000 in
lemma shifted_normal (hr : 0 < R) (hn : 0 ≤ N) (hc : 0 ≤ C) (hB : 0 ≤ B)
    (strip : Strip a R C) (stable : StableAt m a R B) (L : ℝ) (x : Fin m → Arrival)
    (θ : Fin m → ℝ) (h : ∀ i, |θ i| ≤ 1/(4*R)) {b : ℝ} (hb : 0 ≤ b) (j : ℤ) :
    let ls := fun i => layer hr hn strip L true (⟨{x i with tilt := θ i},h i⟩ : Controlled R);
    -(B+C^m*(m*(2*exp (-b/R+(m*N/L^2)*b^2/2)))) * exp (-|(j:ℝ)/2|/(4*R)) ≤
      (propagate (pointMass 0) (List.ofFn ls) j).re := by
  intro ls
  let β := if 0 ≤ (j:ℝ)/2 then 1/(4*R) else -(1/(4*R))
  have p : 0 < 1/(4*R) := by positivity
  have be : |β| = 1/(4*R) := by unfold β; split <;> simp only [abs_neg,abs_of_pos p]
  let t (i) := β+θ i
  have ht (i) : |t i| ≤ 1/R := by
    apply (abs_add_le β (θ i)).trans
    rw [be]
    exact (add_le_add le_rfl (h i)).trans (by field_simp <;> norm_num)
  let rs := normalLayer hn strip L x t ht
  have rel : List.Forall₂ (SameTilt β) (List.ofFn ls) (List.ofFn rs) := by
    apply ofFn_rel
    intro i
    exact ⟨twist_add β (θ i) a,rfl⟩
  have g := stable_normal hn hc hB strip stable L x t ht hb j
  have e := propagate_twist rel (pointMass 0)
  rw [twist_zero] at e
  change _ ≤ (propagate (pointMass 0) (List.ofFn rs) j).re at g
  rw [e,twist,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at g
  have f : β*((j:ℝ)/2) = |(j:ℝ)/2|/(4*R) := by
    unfold β
    split
    · rename_i h; rw [abs_of_nonneg h]; ring
    · rename_i h; rw [abs_of_neg (not_le.mp h)]; ring
  rw [factor,f] at g
  rw [show -|(j:ℝ)/2|/(4*R) = -(|(j:ℝ)/2|/(4*R)) by ring]
  exact untilt_lower g

#print axioms shifted_normal
end
end LongRunVariance.Symbol.Propagation

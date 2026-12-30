import LongRunVariance.Twist

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

/-- Uniform control over the exponential tilts needed for a run. -/
def Strip (a : ℤ → ℂ) (R C : ℝ) :=
  ∀ θ : ℝ, |θ| ≤ 1/R → Summable (twist θ a) ∧ ∀ t, ‖series (twist θ a) t‖ ≤ C

def Built (a : ℤ → ℂ) (R : ℝ) (l : Layer) :=
  ∃ θ : ℝ, |θ| ≤ 1/(4*R) ∧ l.kernel = twist θ a

lemma twist_add (β θ : ℝ) (a : ℤ → ℂ) : twist (β+θ) a = twist β (twist θ a) := by
  funext i
  simp only [twist,factor,add_mul,exp_add,Complex.ofReal_mul,mul_assoc]

lemma shift_run {R C β : ℝ} {a : ℤ → ℂ} (hr : 0 < R) (strip : Strip a R C)
    (hb : |β| ≤ 3/(4*R)) (ls : List Layer) (h : ∀ l ∈ ls, Built a R l) :
    ∃ rs, List.Forall₂ (SameTilt β) ls rs ∧ ∀ r ∈ rs, ∀ t, ‖series r.kernel t‖ ≤ C := by
  induction ls with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons l ls ih =>
    obtain ⟨rs,g,b⟩ := ih (fun i hi => h i (by simp [hi]))
    obtain ⟨θ,v,e⟩ := h l (by simp)
    have le : |β+θ| ≤ 1/R := (abs_add_le _ _).trans (by
      linarith [show 3/(4*R)+1/(4*R) = 1/R by ring])
    obtain ⟨s,u⟩ := strip _ le
    let r : Layer := ⟨twist (β+θ) a,l.diagonal,s,l.contract⟩
    have same : SameTilt β l r := ⟨by rw [e,← twist_add],rfl⟩
    refine ⟨r::rs,.cons same g,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|q
    · exact u
    · exact b i q

theorem strip_entry {R C : ℝ} {a : ℤ → ℂ} (hr : 0 < R) (hc : 0 ≤ C)
    (strip : Strip a R C) (ls : List Layer) (h : ∀ l ∈ ls, Built a R l)
    (j : ℤ) :
    ‖propagate (pointMass 0) ls j‖ ≤ C^ls.length * exp (-3*|(j:ℝ)/2|/(4*R)) := by
  let β := if 0 ≤ (j:ℝ)/2 then 3/(4*R) else -(3/(4*R))
  have hb : |β| ≤ 3/(4*R) := by
    have l : 3/(4*R) ≤ 3/(4*R) := le_rfl
    unfold β
    split <;> simpa only [abs_neg,abs_of_pos (by positivity : 0 < 3/(4*R))] using l
  obtain ⟨rs,g,u⟩ := shift_run hr strip hb ls h
  apply (decay_entry hc g u j).trans_eq
  have e : -(β*((j:ℝ)/2)) = -3*|(j:ℝ)/2|/(4*R) := by
    unfold β
    split
    · rename_i h; rw [abs_of_nonneg h]; ring
    · rename_i h; rw [abs_of_neg (not_le.mp h)]; ring
  rw [e]

#print axioms strip_entry
end
end LongRunVariance.Symbol.Propagation

import LongRunVariance.Propagate

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def factor (β : ℝ) (i : ℤ) := exp (β*((i:ℝ)/2))
def twist (β : ℝ) (v : ℤ → ℂ) (i : ℤ) := (factor β i:ℂ)*v i

lemma factor_add (β : ℝ) (i j : ℤ) : factor β (i+j) = factor β i * factor β j := by
  rw [factor,factor,factor,← exp_add,Int.cast_add]
  congr 1
  ring

lemma convolve_twist (β : ℝ) (a b : ℤ → ℂ) :
    convolve (twist β a) (twist β b) = twist β (convolve a b) := by
  funext j
  rw [twist,convolve,convolve,← tsum_mul_left]
  apply tsum_congr
  intro i
  have e : factor β j = factor β i * factor β (j-i) := by
    rw [← factor_add,show i + (j-i) = j by omega]
  rw [twist,twist,e,Complex.ofReal_mul]
  ring

def SameTilt (β : ℝ) (l r : Layer) :=
  r.kernel = twist β l.kernel ∧ r.diagonal = l.diagonal

lemma propagate_twist {β : ℝ} {ls rs : List Layer} (h : List.Forall₂ (SameTilt β) ls rs)
    (v : ℤ → ℂ) : propagate (twist β v) rs = twist β (propagate v ls) := by
  induction h generalizing v with
  | nil => rfl
  | @cons l r ls rs g h ih =>
    have e : r.step (twist β v) = twist β (l.step v) := by
      funext i
      rw [Layer.step,g.1,g.2,convolve_twist,twist,twist,Layer.step]
      ring
    rw [propagate,propagate,e,ih]

lemma twist_zero (β : ℝ) : twist β (pointMass 0) = pointMass 0 := by
  funext i
  by_cases h : i = 0 <;> simp [twist,pointMass,h,factor]

theorem decay_entry {β C : ℝ} (hc : 0 ≤ C) {ls rs : List Layer}
    (h : List.Forall₂ (SameTilt β) ls rs)
    (bound : ∀ l ∈ rs, ∀ t, ‖series l.kernel t‖ ≤ C) (j : ℤ) :
    ‖propagate (pointMass 0) ls j‖ ≤ C^ls.length * exp (-(β*((j:ℝ)/2))) := by
  have g := entry_bound hc rs bound 0 j
  have e := propagate_twist h (pointMass 0)
  rw [twist_zero] at e
  rw [e,twist,norm_mul,Complex.norm_real,Real.norm_eq_abs,factor,abs_of_pos (exp_pos _),
    ← h.length_eq] at g
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  exact g

#print axioms convolve_twist
#print axioms decay_entry
end
end LongRunVariance.Symbol.Propagation

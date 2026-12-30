import LongRunVariance.SharedNormal

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def multiplier (β u : ℝ) (i : ℤ) := (factor β i:ℂ)*phase (u*((i:ℝ)/2))
def modulate (β u : ℝ) (v : ℤ → ℂ) (i : ℤ) := v i * multiplier β u i

lemma multiplier_add (β u : ℝ) (i j : ℤ) :
    multiplier β u (i+j) = multiplier β u i * multiplier β u j := by
  rw [multiplier,multiplier,multiplier,factor_add,Complex.ofReal_mul,Int.cast_add,add_div,
    mul_add,phase_add]
  ring

lemma convolve_modulate (β u : ℝ) (a b : ℤ → ℂ) :
    convolve (modulate β u a) (modulate β u b) = modulate β u (convolve a b) := by
  funext j
  rw [modulate,convolve,convolve,← tsum_mul_right]
  apply tsum_congr
  intro i
  have e : multiplier β u j = multiplier β u i * multiplier β u (j-i) := by
    rw [← multiplier_add,show i + (j-i) = j by omega]
  rw [modulate,modulate,e]
  ring

def SameModulation (β u : ℝ) (l r : Layer) :=
  r.kernel = modulate β u l.kernel ∧ r.diagonal = l.diagonal

lemma propagate_modulate {β u : ℝ} {ls rs : List Layer} (h : List.Forall₂ (SameModulation β u) ls rs)
    (v : ℤ → ℂ) : propagate (modulate β u v) rs = modulate β u (propagate v ls) := by
  induction h generalizing v with
  | nil => rfl
  | @cons l r ls rs g h ih =>
    have e : r.step (modulate β u v) = modulate β u (l.step v) := by
      funext i
      rw [Layer.step,g.1,g.2,convolve_modulate,modulate,modulate,Layer.step,mul_assoc]
    rw [propagate,propagate,e,ih]

theorem endpoint_identity {a : ℝ} {u z : ℝ} {ls rs : List Layer}
    (h : List.Forall₂ (SameModulation (-u*a) (z*a)) ls rs) :
    endpointTransform (propagate (pointMass 0) ls) (fun i => a*((i:ℝ)/2)) u z =
      ∑' j, propagate (pointMass 0) rs j := by
  have e := propagate_modulate h (pointMass 0)
  rw [show modulate (-u*a) (z*a) (pointMass 0) = pointMass 0 by
    funext j; by_cases q : j = 0 <;> simp [q,pointMass,modulate,multiplier,factor,phase]] at e
  rw [e,endpointTransform]
  apply tsum_congr
  intro i
  simp only [modulate,multiplier,factor,mul_assoc]

#print axioms endpoint_identity
end
end LongRunVariance.Symbol.Propagation

import LongRunVariance.Character
import LongRunVariance.FreeMean
import LongRunVariance.LayerRel

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset

def NearZero (a : ℤ → ℂ) (R ε : ℝ) :=
  ∀ θ u : ℝ, |θ| ≤ 1/R → |u| ≤ 1/R →
    ‖(∑' k, twist θ a k * phase (u*((k:ℝ)/2))) - 1‖ ≤ ε

variable {a : ℤ → ℂ} {R C ε : ℝ}

lemma shifted_close (hr : 0 < R) (near : NearZero a R ε)
    (l : Layer) {θ u : ℝ} (ht : |θ| ≤ 1/R) (hu : |u| ≤ 1/(2*R))
    (h : l.kernel = twist θ a) : closeStep (2*R) ε (shift l u) := by
  intro v hv
  have g : |u+v| ≤ 1/R := (abs_add_le _ _).trans ((add_le_add hu hv).trans_eq (by ring))
  have e (k : ℤ) : (shift l u).kernel k * phase (v*((k:ℝ)/2)) =
      twist θ a k * phase ((u+v)*((k:ℝ)/2)) := by
    simp only [shift,h,add_mul,phase_add,mul_assoc]
  simp_rw [e]
  exact near θ _ ht g

lemma shifted_bound (strip : Strip a R C) (l : Layer) {θ : ℝ} (ht : |θ| ≤ 1/R)
    (h : l.kernel = twist θ a) (u : ℝ) (t : AddCircle (1:ℝ)) :
    ‖series (shift l u).kernel t‖ ≤ C := by
  rw [shift_series,h]
  exact (strip θ ht).2 _

lemma shift_relation {β θ u : ℝ} (l r : Layer)
    (hl : l.kernel = twist θ a) (hr : r.kernel = twist (β+θ) a)
    (diag : r.diagonal = l.diagonal) : SameModulation β u l (shift r u) := by
  refine ⟨?_,diag⟩
  funext k
  rw [twist_add] at hr
  simp only [shift,hr,hl,modulate,multiplier,twist]
  ring

#print axioms shifted_close
#print axioms shift_relation
end
end LongRunVariance.Symbol.Propagation

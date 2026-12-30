import LongRunVariance.LineSecond
import LongRunVariance.SignedStepMain

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Filter

def ProductGoal (n : ℕ) (R K : ℝ) :=
  ∀ (V : ℝ) (h : LineBound n R V), Even n →
    ProductEstimate n (stepMass h.scale.large n) R K (targetWave (1/24))

lemma LineBound.near {n : ℕ} {R B J : ℝ} (h : LineBound n R B) (u : LocalSymbol n R J) :
    NearZero (onOdd (stepMass h.scale.large n)) R (J/((n:ℝ)*R^2)) := by
  intro θ x hθ hx
  rw [h.eval_shift hθ]
  exact u _ (h.square_shift hθ hx)

lemma tail_weaken {R T x : ℝ} (p : 0 < R) (t : R ≤ T) :
    exp (-2*|x|/R) ≤ exp (-|x|/T) := by
  rw [exp_le_exp,neg_mul,neg_div,neg_div,neg_le_neg_iff]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) p t).trans
    (div_le_div_of_nonneg_right (by linarith [abs_nonneg x]) p.le)

def productCost (K : ℝ) := K+K^8/(targetConstant (1/24))^7

theorem step_conditions {R T D J K : ℝ} {n : ℕ} (d : 0 ≤ D) (t : R ≤ T)
    (h : LineBound n R (exp (D/n))) (u : LocalSymbol n R J)
    (g : ProductGoal n R K) (e : Even n) :
    StepConditions (stepMass h.scale.large n) (max (2*J) (exp D)) (productCost K) D J R T n := by
  obtain ⟨v,a,b⟩ := h.second_moment u
  obtain ⟨p,q⟩ := target_positive (by norm_num : (0:ℝ) < 1/24)
  refine ⟨h.mass_total,mass_symmetric _ _,⟨v,a,b.trans (div_le_div_of_nonneg_right
    (le_max_left _ _) h.scale.pos.le)⟩,?_,h.strip,
    integer_of_estimate h.scale.rpos p q (g _ h e),h.near u⟩
  intro i
  exact (h.tail i).trans (mul_le_mul ((exp_le_exp.mpr (div_le_self d h.scale.size)).trans
    (le_max_right _ _)) (tail_weaken h.scale.rpos t) (exp_pos _).le
    ((exp_pos _).le.trans (le_max_right _ _)))

#print axioms step_conditions
end
end LongRunVariance.Symbol.Propagation

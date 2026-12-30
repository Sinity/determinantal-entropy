import LongRunVariance.JetTower
import LongRunVariance.JetLinear
import LongRunVariance.LogCenter

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma uniform_log (m : ℕ) (hm : m < 46) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i ≤ m, LogApprox i K := by
  induction m with
  | zero =>
    obtain ⟨K,h⟩ := log_approx 0 hm
    exact ⟨K,h.1,fun i hi => by rwa [show i = 0 by omega]⟩
  | succ m ih =>
    obtain ⟨A,a,b⟩ := ih (by omega)
    obtain ⟨B,c⟩ := log_approx (m+1) hm
    refine ⟨max A B,le_max_of_le_left a,fun i hi => ⟨le_max_of_le_left a,?_⟩⟩
    intro R hr z hz x
    have p := zero_lt_one.trans_le hr
    have q := gauge_pos (by positivity : 0 < 1/R^8) x
    rcases Nat.eq_or_lt_of_le hi with e|e
    · subst i
      exact (c.2 R hr z hz x).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    · exact ((b i (by omega)).2 R hr z hz x).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

def logDifference (R : ℝ) (z : ℂ) :=
  logSmooth R z 0 - (fun y => (logBase (1/R^8) y:ℂ))

theorem log_jet : ∃ A : ℝ, 0 ≤ A ∧ ∀ R : ℝ, 1 ≤ R → ∀ z : ℂ, ‖z‖ ≤ 2 →
    ∀ x : ℝ, JetCap 42 x (gauge (1/R^8) x) (A/(R*gauge (1/R^8) x)) (logDifference R z) := by
  obtain ⟨A,a,b⟩ := uniform_log 42 (by decide)
  refine ⟨A,a,?_⟩
  intro R hr z hz x
  have p := zero_lt_one.trans_le hr
  have q := gauge_pos (by positivity : 0 < 1/R^8) x
  obtain ⟨f,u⟩ := smooth_tower p z
  obtain ⟨g,v⟩ := complex_tower (logBase_smooth (by positivity : 0 < 1/R^8))
  refine ⟨f.sub g,by positivity,?_⟩
  intro i hi
  have e := (b i hi).2 R hr z hz x
  rw [logDraw,zero_div,add_zero] at e
  rw [logDifference,iteratedDeriv_sub (f.of_le (by exact_mod_cast hi)).contDiffAt
    (g.of_le (by exact_mod_cast hi)).contDiffAt,u i hi,v i hi]
  apply (mul_le_mul_of_nonneg_left e (pow_nonneg q.le i)).trans_eq
  rw [pow_succ]
  field_simp
  ring

#print axioms log_jet
end
end LongRunVariance.Symbol.Propagation

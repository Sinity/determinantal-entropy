import LongRunVariance.AverageJet
import LongRunVariance.ThickJet

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def smoothError {n : ℕ} (R : ℝ) (z : Fin n → ℂ) :=
  thickWave R * (fun x => Complex.exp (averageError R z x)-1)

def errorCost (A : ℝ) := 2^42*(1+weightConst)*incrementCap 41 A*A

lemma errorCost_nonneg {A : ℝ} (a : 0 ≤ A) : 0 ≤ errorCost A :=
  mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (add_nonneg zero_le_one weightConst_pos.le)) (incrementCap_pos _ a).le) a

lemma error_algebra {R r A : ℝ} (p : 0 < R) (q : 0 < r) :
    2^42*((1+weightConst)*r^47)*(incrementCap 41 A*(A/(R*r))) =
      errorCost A/R*r^46 := by
  unfold errorCost
  field_simp
  <;> ring

theorem error_jet : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < (n:ℝ) →
    ∀ R : ℝ, 1 ≤ R → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 2) → ∀ x : ℝ,
      JetCap 42 x (gauge (1/R^8) x) (C/R*gauge (1/R^8) x^46) (smoothError R z) := by
  obtain ⟨A,a,b⟩ := average_jet
  refine ⟨errorCost A,errorCost_nonneg a,?_⟩
  intro n hn R hr z hz x
  have p := zero_lt_one.trans_le hr
  have q := gauge_pos (by positivity : 0 < 1/R^8) x
  have d := JetCap.increment (m := 41) (b n hn R hr z hz x) q (div_le_self a (gauge_floor hr x))
  rw [← error_algebra p q]
  exact (thick_jet p x).mul d q.le

#print axioms error_jet
end
end LongRunVariance.Symbol.Propagation

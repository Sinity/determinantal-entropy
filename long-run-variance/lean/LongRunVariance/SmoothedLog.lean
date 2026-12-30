import LongRunVariance.GaussianDom
import LongRunVariance.LogPeriod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory Set Filter Topology

def logDraw (R : ℝ) (n : ℕ) (x v : ℝ) : ℂ :=
  Complex.ofReal (iteratedDeriv n (logBase (1/R^8)) (x+v/R))

def logSmooth (R : ℝ) (z : ℂ) (n : ℕ) (x : ℝ) :=
  ∫ v : ℝ, bell z v * logDraw R n x v

lemma logDraw_continuous {R : ℝ} (hr : 0 < R) {n : ℕ} (hn : n ≤ 46) (x : ℝ) :
    Continuous (logDraw R n x) :=
  Complex.continuous_ofReal.comp ((log_cont (by positivity : 0 < 1/R^8) hn).comp
    (continuous_const.add (continuous_id.div_const R)))

lemma draw_bound {R : ℝ} (hr : 0 < R) {n : ℕ} (hn : n ≤ 46) :
    ∃ C : ℝ, ∀ x v : ℝ, ‖logDraw R n x v‖ ≤ C := by
  obtain ⟨C,c⟩ := log_uniform (by positivity : 0 < 1/R^8) hn
  refine ⟨C,fun x v => ?_⟩
  rw [logDraw,Complex.norm_real]
  exact c _

lemma draw_integrable {R : ℝ} (hr : 0 < R) {n : ℕ} (hn : n ≤ 46) (z : ℂ) (x : ℝ) :
    Integrable (fun v => bell z v * logDraw R n x v) := by
  obtain ⟨C,c⟩ := draw_bound hr hn
  exact bell_bounded_mul z (logDraw_continuous hr hn x) (c x)

lemma draw_deriv {R : ℝ} (hr : 0 < R) {n : ℕ} (hn : n < 46) (x v : ℝ) :
    HasDerivAt (fun y => logDraw R n y v) (logDraw R (n+1) x v) x := by
  have g := ((contDiff_nat_iff_iteratedDeriv (n := 46)).mp
    (logBase_smooth (by positivity : 0 < 1/R^8))).2 n hn
  have d := (g (x+v/R)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const (v/R))
  rw [mul_one,← iteratedDeriv_succ] at d
  exact d.ofReal_comp

theorem logSmooth_deriv {R : ℝ} (hr : 0 < R) {n : ℕ} (hn : n < 46) (z : ℂ) (x : ℝ) :
    HasDerivAt (logSmooth R z n) (logSmooth R z (n+1) x) x := by
  obtain ⟨C,c⟩ := draw_bound hr hn
  have b : ∀ᵐ v : ℝ, ∀ y ∈ (univ : Set ℝ),
      ‖bell z v * logDraw R (n+1) y v‖ ≤ ‖bell z v‖ * C := by
    exact Eventually.of_forall fun v y _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (c y v) (norm_nonneg _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y v => bell z v * logDraw R n y v)
    (F' := fun y v => bell z v * logDraw R (n+1) y v)
    (x₀ := x) (s := univ) univ_mem
    (Eventually.of_forall fun y => (draw_integrable hr hn.le z y).aestronglyMeasurable)
    (draw_integrable hr hn.le z x) (draw_integrable hr hn z x).aestronglyMeasurable
    b ((bell_integrable z).norm.mul_const C)
    (Eventually.of_forall fun v y _ => (draw_deriv hr hn y v).const_mul (bell z v))).2

#print axioms logSmooth_deriv
end
end LongRunVariance.Symbol.Propagation

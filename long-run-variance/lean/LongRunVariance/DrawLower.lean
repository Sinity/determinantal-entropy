import LongRunVariance.DrawPositive

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory Set
variable {a δ : ℝ}

lemma draw_lower (ha : 0 < a) (d : ℝ) (f : Wave) (h : ∀ x, 0 ≤ (f x).re) (t : ℝ) :
    (∫ u in (0:ℝ)..a, (f (turn (t+d*u))).re) ≤ (draw ha d f (turn t)).re := by
  change _ ≤ Complex.reCLM (∫ u in (0:ℝ)..a, drawTerm d f (turn t) u)
  rw [← Complex.reCLM.intervalIntegral_comp_comm ((draw_continuous d f _).intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on ha.le
    ((by fun_prop : Continuous (fun u => (f (turn (t+d*u))).re)).intervalIntegrable _ _)
    ((Complex.reCLM.continuous.comp (draw_continuous d f (turn t))).intervalIntegrable _ _)
  intro x hx
  change _ ≤ (drawTerm d f (turn t) x).re
  simp only [drawTerm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,turn_add]
  exact le_mul_of_one_le_left (h _) (one_le_exp_iff.mpr hx.1)

lemma draw_window (ha : 0 < a) (d : ℝ) (f : Wave) (h : ∀ x, 0 ≤ (f x).re) (t : ℝ)
    {l B : ℝ} (hd : 0 ≤ δ) (lo : 0 ≤ l) (hi : l+δ ≤ a)
    (b : ∀ u ∈ Icc l (l+δ), B ≤ (f (turn (t+d*u))).re) :
    δ*B ≤ (draw ha d f (turn t)).re := by
  let g (u : ℝ) := (f (turn (t+d*u))).re
  have c : Continuous g := by unfold g; fun_prop
  have le : l ≤ l+δ := by linarith
  apply le_trans _ (draw_lower ha d f h t)
  apply le_trans _ (intervalIntegral.integral_mono_interval (f := g) lo le hi
    (Filter.Eventually.of_forall (fun _ => h _)) (c.intervalIntegrable _ _))
  have e := intervalIntegral.integral_mono_on le
    (intervalIntegrable_const (μ := volume) (c := B)) (c.intervalIntegrable _ _) b
  simpa only [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] using e

def localMass (f : Wave) (s δ : ℝ) := ∫ u in s-δ..s+δ, (f (turn u)).re

lemma draw_cover (ha : 0 < a) (f : Wave) (h : ∀ x, 0 ≤ (f x).re)
    {s t : ℝ} (hd : 0 ≤ δ) (lo : t ≤ s-δ) (hi : s+δ ≤ t+a) :
    localMass f s δ ≤ (draw ha 1 f (turn t)).re := by
  apply le_trans _ (draw_lower ha 1 f h t)
  simp only [one_mul]
  rw [intervalIntegral.integral_comp_add_left (fun x => (f (turn x)).re),add_zero]
  exact intervalIntegral.integral_mono_interval lo (by linarith) hi
    (Filter.Eventually.of_forall (fun _ => h _))
    ((by fun_prop : Continuous (fun x => (f (turn x)).re)).intervalIntegrable _ _)

#print axioms draw_window
#print axioms draw_cover
end
end LongRunVariance.Symbol.Propagation

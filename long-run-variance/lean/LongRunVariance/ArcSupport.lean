import LongRunVariance.DrawSupport
import LongRunVariance.DrawDensity
import Mathlib.Topology.UrysohnsLemma

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Set
variable {a : ℝ}

lemma wave_zero (f : Wave) (h : ∀ j, coeff j f = 0) : f = 0 := by
  have e : AddCircle.fourierCoeff f = fun _ => 0 := funext h
  have sm : Summable (AddCircle.fourierCoeff f) := by rw [e]; exact summable_zero
  have g := AddCircle.hasSum_fourier_series_of_summable (f := f) sm
  have z (i : ℤ) : AddCircle.fourierCoeff f i • AddCircle.fourier i = (0:Wave) := by
    rw [e]; exact zero_smul ℂ (AddCircle.fourier i : Wave)
  simp_rw [z] at g
  exact g.unique hasSum_zero

lemma arc_product (ha : 0 < a) (f : Wave) (hf : ∀ y ∈ drawArc a, f y = 0) :
    f*densityWave a = 0 := by
  apply wave_zero
  intro j
  have h := vanishes_off_arc ha (AddCircle.fourier (-j)*f)
    (fun y hy => by rw [ContinuousMap.mul_apply,hf y hy,mul_zero])
  rw [density_identity ha,mul_assoc,coeff_shift,zero_sub,neg_neg] at h
  exact h

theorem density_support (ha : 0 < a) (x : Torus) (h : x ∉ drawArc a) :
    densityWave a x = 0 := by
  obtain ⟨f,u,v,_⟩ := exists_continuous_zero_one_of_isClosed (arc_closed a)
    (isClosed_singleton (x := x)) (Set.disjoint_singleton_right.mpr h)
  let g : Wave := ⟨fun y => (f y:ℂ),by fun_prop⟩
  have b : ∀ y ∈ drawArc a, g y = 0 := by
    intro y hy
    change (f y:ℂ) = 0
    rw [show f y = 0 from u hy,Complex.ofReal_zero]
  have c : g x = 1 := by
    change (f x:ℂ) = 1
    rw [show f x = 1 from v (mem_singleton x),Complex.ofReal_one]
  have e := ContinuousMap.congr_fun (arc_product ha g b) x
  rwa [ContinuousMap.mul_apply,c,one_mul,ContinuousMap.zero_apply] at e

lemma angle_twice (t : ℝ) : angle t + angle t = turn t := by
  rw [angle,← AddCircle.coe_add,turn]
  congr 1
  ring

theorem target_support (ha : 0 < a) (t : ℝ) (h : turn t ∉ drawArc a) :
    targetWave a (angle t) = 0 := by
  have e := density_support ha _ h
  rw [← angle_twice,density_double ha] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast (atom_mass_pos ha).ne')

#print axioms target_support
end
end LongRunVariance.Symbol.Propagation

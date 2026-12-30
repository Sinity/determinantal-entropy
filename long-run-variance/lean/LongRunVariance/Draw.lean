import LongRunVariance.AtomIntegral

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory

abbrev Torus := AddCircle (1:ℝ)
def turn (x : ℝ) : Torus := ↑(x/(2*π))

@[fun_prop] lemma turn_continuous : Continuous turn := by unfold turn; fun_prop

lemma turn_add (x y : ℝ) : turn (x+y) = turn x + turn y := by
  rw [turn,add_div,AddCircle.coe_add]; rfl

lemma turn_character (j : ℤ) (x : ℝ) :
    AddCircle.fourier j (turn x) = phase (x*j) := by
  rw [turn,AddCircle.fourier_coe_apply,phase]
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  congr 1
  field_simp
  <;> ring

def drawTerm (d : ℝ) (f : Wave) (x : Torus) (u : ℝ) := (exp u:ℂ)*f (x+turn (d*u))

lemma draw_continuous (d : ℝ) (f : Wave) (x : Torus) : Continuous (drawTerm d f x) := by
  unfold drawTerm
  fun_prop

def drawWave (a d : ℝ) (f : Wave) : Wave where
  toFun x := ∫ u in (0:ℝ)..a, drawTerm d f x u
  continuous_toFun := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry drawTerm
    fun_prop

lemma draw_norm {a : ℝ} (ha : 0 < a) (d : ℝ) (f : Wave) :
    ‖drawWave a d f‖ ≤ (exp a*a)*‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  have b (u : ℝ) (h : u ∈ Set.uIoc 0 a) : ‖drawTerm d f x u‖ ≤ exp a*‖f‖ := by
    rw [Set.uIoc_of_le ha.le] at h
    rw [drawTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact mul_le_mul (exp_le_exp.mpr h.2) (f.norm_coe_le_norm _) (norm_nonneg _) (exp_pos _).le
  apply (intervalIntegral.norm_integral_le_of_norm_le_const b).trans_eq
  rw [sub_zero,abs_of_pos ha]
  ring

def draw {a : ℝ} (ha : 0 < a) (d : ℝ) : Wave →L[ℂ] Wave :=
  LinearMap.mkContinuous
    ({ toFun := drawWave a d
       map_add' := by
         intro f g
         ext x
         change (∫ u in (0:ℝ)..a, drawTerm d (f+g) x u) =
           (∫ u in (0:ℝ)..a, drawTerm d f x u) + ∫ u in (0:ℝ)..a, drawTerm d g x u
         rw [← intervalIntegral.integral_add (draw_continuous d f x |>.intervalIntegrable _ _)
           (draw_continuous d g x |>.intervalIntegrable _ _)]
         simp [drawTerm,mul_add]
       map_smul' := by
         intro c f
         ext x
         change (∫ u in (0:ℝ)..a, drawTerm d (c • f) x u) = c * ∫ u in (0:ℝ)..a, drawTerm d f x u
         rw [← intervalIntegral.integral_const_mul]
         simp [drawTerm,mul_left_comm] } : Wave →ₗ[ℂ] Wave)
    (exp a*a) (draw_norm ha d)

#print axioms draw
end
end LongRunVariance.Symbol.Propagation

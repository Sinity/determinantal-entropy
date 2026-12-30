import LongRunVariance.Products

noncomputable section
namespace LongRunVariance.Symbol
open MeasureTheory
variable {X : Type} [Countable X]

def atoms (v : X → ℝ) (w : X → ℝ) :=
  Measure.sum fun x => ENNReal.ofReal (w x) • Measure.dirac (v x)

lemma atoms_finite (v : X → ℝ) {w : X → ℝ} (pos : ∀ i, 0 ≤ w i) (h : Summable w) :
    IsFiniteMeasure (atoms v w) := by
  constructor
  rw [atoms,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul,mul_one,← ENNReal.ofReal_tsum_of_nonneg pos h]
  exact ENNReal.ofReal_lt_top

lemma atoms_sum (v : X → ℝ) {w : X → ℝ} (pos : ∀ i, 0 ≤ w i)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E)
    (h : Summable (fun x => w x * ‖f (v x)‖)) :
    Integrable f (atoms v w) ∧ HasSum (fun x => w x • f (v x)) (∫ y, f y ∂atoms v w) := by
  have g : Summable (fun x => (ENNReal.ofReal (w x)).toReal * ‖f (v x)‖) := by
    simpa only [ENNReal.toReal_ofReal (pos _)] using h
  refine ⟨integrable_sum_dirac (by simp) g,?_⟩
  simpa only [atoms,ENNReal.toReal_ofReal (pos _)] using
    (hasSum_integral_sum_dirac (f := f) (x := v) (c := fun i => ENNReal.ofReal (w i)) (by simp) g)

def wave (t x : ℝ) := Complex.exp (↑(x*t) * Complex.I)
lemma wave_norm (t x : ℝ) : ‖wave t x‖ = 1 := by simp [wave,Complex.norm_exp]

lemma fourier (μ : Measure ℝ) (t : ℝ) : charFun μ t = ∫ x, wave t x ∂μ := by
  rw [charFun_apply_real]
  simp [wave,mul_comm]

lemma signed_identity {μ : Measure ℝ} [IsFiniteMeasure μ] {w v : X → ℝ}
    (hw : Summable w) (h : transforms w v (charFun μ)) :
    μ + atoms v (fun x => |w x|) = atoms v (fun x => w x + |w x|) := by
  have p (x : X) := abs_nonneg (w x)
  have q (x : X) : 0 ≤ w x + |w x| := by linarith [neg_le_abs (w x)]
  have a : Summable (fun x => |w x|) := hw.abs
  haveI := atoms_finite v p a
  haveI := atoms_finite v q (hw.add a)
  apply Measure.ext_of_charFun
  funext t
  have hi : Integrable (wave t) μ :=
    Integrable.of_bound (by unfold wave; fun_prop) 1 (Filter.Eventually.of_forall
      fun x => (wave_norm _ _).le)
  obtain ⟨ha,sa⟩ := atoms_sum v p (wave t) (by simpa only [wave_norm,mul_one] using a)
  obtain ⟨_,sb⟩ := atoms_sum v q (wave t) (by simpa only [wave_norm,mul_one] using hw.add a)
  rw [fourier,fourier,integral_add_measure hi ha,← fourier]
  have g := (h t).add sa
  simp only [add_smul] at sb
  exact g.unique sb

#print axioms signed_identity

theorem signed_moment {μ : Measure ℝ} [IsFiniteMeasure μ] {w v : X → ℝ}
    (hw : Summable w) (h : transforms w v (charFun μ)) (f : ℝ → ℝ)
    (hf : Summable (fun x => w x * f (v x))) :
    Integrable f μ ∧ HasSum (fun x => w x * f (v x)) (∫ x, f x ∂μ) := by
  have p (x : X) := abs_nonneg (w x)
  have q (x : X) : 0 ≤ w x + |w x| := by linarith [neg_le_abs (w x)]
  have a : Summable (fun x => |w x| * ‖f (v x)‖) := by
    simpa only [Real.norm_eq_abs,abs_mul] using hf.abs
  have b : Summable (fun x => (w x + |w x|) * ‖f (v x)‖) := by
    apply Summable.of_nonneg_of_le _ _ (a.add a)
    · exact fun x => mul_nonneg (q x) (norm_nonneg _)
    · intro x
      rw [add_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) _
  obtain ⟨_,sa⟩ := atoms_sum v p f a
  obtain ⟨hb,sb⟩ := atoms_sum v q f b
  rw [← signed_identity hw h] at hb sb
  have hb := integrable_add_measure.mp hb
  rw [integral_add_measure hb.left hb.right] at sb
  have g := sb.sub sa
  simp only [smul_eq_mul,add_mul,add_sub_cancel_right] at g
  exact ⟨hb.left,g⟩

#print axioms signed_moment
end LongRunVariance.Symbol

import LongRunVariance.TwoSite
import LongRunVariance.Prefix

noncomputable section
namespace LongRunVariance.Symbol

/-- Symmetry of a signed mass is expressed on its integer labels. -/
structure EvenMass (w x : ℤ → ℝ) (v : ℝ) : Prop where
  mass : HasSum w 1
  second : HasSum (fun i => w i * x i ^ 2) v
  reflection : ∃ e : ℤ ≃ ℤ, ∀ i, w (e i) = w i ∧ x (e i) = -x i

variable {w x : ℤ → ℝ} {v : ℝ}

theorem EvenMass.centered (h : EvenMass w x v) : Centered w x v := by
  refine ⟨h.mass,?_,h.second⟩
  let f := fun i => w i * x i
  have s : Summable f := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (h.mass.summable.norm.add h.second.summable.norm))
    intro i
    simp only [f,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (x i))]
    have b : |x i| ≤ 1 + x i ^ 2 := by nlinarith [sq_abs (x i),sq_nonneg (|x i|-1)]
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left b (abs_nonneg (w i))
  obtain ⟨e,he⟩ := h.reflection
  have a : f ∘ e = -f := by
    funext i
    simp only [Function.comp_apply,f,(he i).1,(he i).2,mul_neg,Pi.neg_apply]
  have z := e.hasSum_iff.mpr s.hasSum
  rw [a] at z
  have k := z.unique s.hasSum.neg
  exact (show (∑' i, f i) = 0 by linarith) ▸ s.hasSum

def series (w x : ℤ → ℝ) (t : ℝ) :=
  ∑' i, w i • Complex.exp (↑(x i * t) * Complex.I)

lemma EvenMass.series_sum (h : EvenMass w x v) : transforms w x (series w x) := by
  intro t
  apply Summable.hasSum
  apply Summable.of_norm
  simpa only [norm_smul,Complex.norm_exp_ofReal_mul_I,mul_one] using h.mass.summable.norm

lemma EvenMass.at_zero (h : EvenMass w x v) : series w x 0 = 1 := by
  apply (h.series_sum 0).unique
  simpa [Complex.real_smul] using (Complex.hasSum_ofReal.mpr h.mass)

lemma EvenMass.even (h : EvenMass w x v) (t : ℝ) : series w x (-t) = series w x t := by
  obtain ⟨e,he⟩ := h.reflection
  apply (h.series_sum (-t)).unique
  have a := e.hasSum_iff.mpr (h.series_sum t)
  convert a using 1
  funext i
  simp only [Function.comp_apply,(he i).1,(he i).2,neg_mul,mul_neg]

def ofEven {q p : ℤ → ℝ} {u : ℝ} (a : EvenMass q step v)
    (b : EvenMass p (fun k : ℤ => (k:ℝ)) u) : Symbol :=
  ⟨series q step,series p (fun k => k),a.at_zero,b.at_zero,a.even,b.even⟩

#print axioms EvenMass.centered
#print axioms EvenMass.even
end LongRunVariance.Symbol

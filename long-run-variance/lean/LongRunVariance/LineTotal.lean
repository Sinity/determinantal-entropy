import LongRunVariance.LineSeries

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma embedOdd_injective : Function.Injective embedOdd := by
  intro i j h
  unfold embedOdd at h
  omega

lemma odd_restrict {A : ℤ → ℝ} (f : ℤ → ℂ) {s : ℂ}
    (h : HasSum (fun j => onOdd A j * f j) s) :
    HasSum (fun i => (A i:ℂ)*f (embedOdd i)) s := by
  have g : HasSum ((fun j => onOdd A j * f j) ∘ embedOdd) s := by
    refine (embedOdd_injective.hasSum_iff ?_).mpr h
    intro j hj
    have e : embedOdd (j/2) ≠ j := fun a => hj ⟨_,a⟩
    simp [onOdd,e]
  simpa only [Function.comp_def,odd_eq] using g

lemma tilt_zero (a : ℤ → ℂ) : twist 0 a = a := by
  ext j
  simp [twist,factor]

namespace LineBound
variable {n : ℕ} {R B : ℝ} (h : LineBound n R B)

lemma untwisted : Summable (onOdd (stepMass h.scale.large n)) := by
  have p := h.scale.rpos
  simpa only [tilt_zero] using h.finite (θ := 0) (by rw [abs_zero]; positivity)

theorem mass_total : HasSum (stepMass h.scale.large n) 1 := by
  have p := h.scale.rpos
  have e := h.eval_shift (θ := 0) (by rw [abs_zero]; positivity) 0
  simp only [tilt_zero,zero_mul,phase,Complex.ofReal_zero,Complex.exp_zero,mul_one,
    sub_zero,symbol_zero h.scale.large h.scale.unit] at e
  have g := odd_restrict (A := stepMass h.scale.large n) (fun _ => 1)
    (s := 1) (by simpa only [mul_one,e] using h.untwisted.hasSum)
  apply Complex.hasSum_ofReal.mp
  simpa using g

include h in
lemma square_shift {θ x : ℝ} (hθ : |θ| ≤ 1/R) (hx : |x| ≤ 1/R) :
    ‖(R:ℂ)*((x:ℂ)-θ*Complex.I)‖ ≤ 2 := by
  have p := h.scale.rpos
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) p.le).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_add]
  have a := (le_div_iff₀ p).mp hθ
  have b := (le_div_iff₀ p).mp hx
  linarith

#print axioms mass_total
end LineBound
end
end LongRunVariance.Symbol.Propagation

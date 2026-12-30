import LongRunVariance.SymbolCauchy

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Metric

lemma symbol_real_deriv {R : ℝ} (hr : 1 ≤ R) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => stepSymbol n R y) (deriv (stepSymbol n R) x) x := by
  have p := zero_lt_one.trans_le hr
  exact (symbol_diff hr n (z := x) (by simp; positivity)).hasDerivAt.comp_ofReal

lemma symbol_second {R : ℝ} (hr : 1 ≤ R) (n : ℕ) :
    HasDerivAt (fun y : ℝ => deriv (stepSymbol n R) y) (iteratedDeriv 2 (stepSymbol n R) 0) 0 := by
  have p := zero_lt_one.trans_le hr
  have d : DifferentiableOn ℂ (stepSymbol n R) (ball (0:ℂ) (2/R)) := by
    intro z hz
    have e : ‖z‖ < 2/R := by simpa [mem_ball] using hz
    exact (symbol_diff hr n ((Complex.abs_im_le_norm z).trans e.le)).differentiableWithinAt
  have g : DifferentiableAt ℂ (deriv (stepSymbol n R)) ((0:ℝ):ℂ) :=
    (d.deriv isOpen_ball).differentiableAt (by rw [Complex.ofReal_zero]; exact ball_mem_nhds _ (by positivity))
  have a := g.hasDerivAt.comp_ofReal
  rw [Complex.ofReal_zero] at a
  rw [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
  exact a

#print axioms symbol_second
end
end LongRunVariance.Symbol.Propagation

import LongRunVariance.SymbolLocal
import Mathlib.Analysis.Complex.Liouville

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Metric

def LocalSymbol (n : ℕ) (R J : ℝ) :=
  ∀ z : ℂ, ‖(R:ℂ)*z‖ ≤ 2 → ‖stepSymbol n R z - 1‖ ≤ J/((n:ℝ)*R^2)

theorem symbol_cauchy {R J : ℝ} {n : ℕ} (h : SymbolScale n R) (u : LocalSymbol n R J) :
    ‖iteratedDeriv 2 (stepSymbol n R) 0‖ ≤ 2*J/n := by
  have p := h.rpos
  have q := h.pos
  have a : DiffContOnCl ℂ (fun z => stepSymbol n R z - 1) (ball 0 (1/R)) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have e : ‖z‖ ≤ 1/R := by simpa [mem_closedBall] using closure_ball_subset_closedBall hz
    have b := (Complex.abs_im_le_norm z).trans (e.trans
      (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) p.le))
    exact ((symbol_diff h.large n b).sub_const 1).differentiableWithinAt
  have b (z : ℂ) (hz : z ∈ sphere (0:ℂ) (1/R)) :
      ‖stepSymbol n R z - 1‖ ≤ J/((n:ℝ)*R^2) := by
    apply u
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,
      show ‖z‖ = 1/R by simpa [mem_sphere] using hz,mul_div_cancel₀ _ p.ne']
    norm_num
  have g := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by positivity) a b
  have e : deriv (fun z => stepSymbol n R z - 1) = deriv (stepSymbol n R) :=
    funext fun _ => deriv_sub_const _
  rw [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ',e,← iteratedDeriv_succ'] at g
  apply g.trans_eq
  norm_num [Nat.factorial]
  field_simp

#print axioms symbol_cauchy
end
end LongRunVariance.Symbol.Propagation

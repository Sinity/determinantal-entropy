import LongRunVariance.EndShift
import LongRunVariance.ExceptionRate
import LongRunVariance.Fixed

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
variable {n : ℕ} {A : ℤ → ℝ} {D B E N R T L : ℝ}

/-- The fixed-endpoint estimate for the actual signed empty record.
All remaining Fourier hypotheses are on the one-step symbol. -/
theorem fixed_symbol (s : Fin (n+1) → ℤ) (hm : 100 ≤ (n+1:ℝ))
    (hn : 1 ≤ N) (he : N = log (n+1:ℝ)) (hr : R = 100*N)
    (ht : T = 100000*R*N) (hl : L^2 = (n+1:ℝ)*T^2) (lp : 0 < L)
    (hB : 0 ≤ B)
    (strip : Strip (onOdd A) R (exp (D/(n+1:ℝ))))
    (stable : StableAt (n+1) (onOdd A) R (B/R^8))
    (rate : 62208*exp (D/(n+1:ℝ))^(n+1)*(n+1:ℝ)*N*R^4/L^3 ≤ E/R^8)
    (good : ∀ i, |suffixScore N L (observed s) i| ≤ 2*(1/(100*R))) :
    -((B+2*exp D+E)/R^8*exp (-|(ending s:ℝ)/2|/(4*R))) ≤ emptyKernel A N L s := by
  have rp : 1 ≤ R := by linarith
  have p : 0 < R := by linarith
  have np : 0 ≤ N := by linarith
  have er := exception_rate (m := n+1) (by push_cast; exact hm) hn
    (by push_cast; exact he) hr ht (by push_cast; exact hl) D
  rw [Nat.cast_add,Nat.cast_one] at er
  apply fixed_lower rp np lp (exp_pos _).le strip s good rate
  intro h
  have q := shifted_normal p np (exp_pos _).le (by positivity) strip stable L
    (pathArrival N L s) (tilt (pathScore N L s)) h (by positivity : 0 ≤ 200*N*R) (ending s)
  dsimp only at q
  rw [Nat.cast_add,Nat.cast_one] at q
  apply le_trans _ q
  rw [neg_mul,add_div]
  exact neg_le_neg (mul_le_mul_of_nonneg_right (add_le_add le_rfl er) (exp_pos _).le)

#print axioms fixed_symbol
end
end LongRunVariance.Symbol.Propagation

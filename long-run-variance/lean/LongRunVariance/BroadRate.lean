import LongRunVariance.PieceRate

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def pairPrice (m n : ℕ) (C ε R b N L T : ℝ) :=
  broadLoss (C^m) (C^n) (runLoss m C ε R b N L) (runLoss n C ε R b N L)
    (replacementLoss m C R N L) (replacementLoss n C R N L) R T

set_option maxHeartbeats 600000 in
theorem broad_rate {t m n : ℕ} (ht : 100 ≤ (t:ℝ)) (hm : m ≤ t) (hn : n ≤ t)
    (length : 1 ≤ m+n) {D J N R T L : ℝ} (hd : 0 ≤ D) (hj : 0 ≤ J)
    (hn' : 1 ≤ N) (he : N = log t) (hr : R = 100*N)
    (hT : T = 100000*R*N) (hl : L^2 = t*T^2) (lp : 0 < L)
    (q : 62208*exp (D/t)^t*t*N*R^4/L^3 ≤ (62208000*exp D)/R^8)
    (sm : priceC (exp D) J/R^2 ≤ 1/2) :
    pairPrice m n (exp (D/t)) (J/((t:ℝ)*R^2)) R (400*N*R) N L T ≤
      ((m:ℝ)+n)/(2*t) := by
  have tp : 0 < (t:ℝ) := by linarith
  have rp : 0 < R := by linarith
  have np : 0 < N := by linarith
  have hz := power_small ht (hr.trans (by rw [he])) rp
  have eq : exp (D/t)^t = exp D := by rw [← exp_natCast_mul,show (t:ℝ)*(D/t) = D by field_simp]
  rw [eq] at q
  have q' : t*stepPrice (exp D) N R L ≤ 62208000*exp D/R^8 :=
    le_trans (le_of_eq (by unfold stepPrice; ring)) q
  have cost := (scaled_price tp (exp_pos D).le (by linarith) q' hz (J := J)).trans sm
  have a := piece_rate tp hm hd hj hn' he rp hT hl lp
  have b := piece_rate tp hn hd hj hn' he rp hT hl lp
  have w := (broad_tails tp (le_refl _) hn' he rp hT hl).2
  unfold pairPrice
  apply (budget_bound (by positivity) (by positivity) (by unfold runLoss loss; positivity)
    (by unfold replacementLoss; positivity) (by unfold replacementLoss; positivity)
    (by unfold freePrice; positivity) (one_le_exp_iff.mpr hd) (by positivity)
    (by positivity) (by positivity) (by exact_mod_cast length)
    (run_power tp hm hd) (run_power tp hn hd) a.1 b.1 a.2 b.2 w.1 w.2).trans
  rw [show ((m:ℝ)+n)/(2*t) = ((m:ℝ)+n)*(1/(2*t)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  linarith only [cost]

#print axioms broad_rate
end
end LongRunVariance.Symbol.Propagation

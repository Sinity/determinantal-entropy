import LongRunVariance.Payoff

noncomputable section
namespace LongRunVariance.Symbol
open Real Finset

def distanceSlot : Slot → ℝ := Sum.elim (fun _ => 0) (fun d => |(d:ℝ)|/2)
def distanceCode {n : ℕ} (c : ChargeCode n) := ∑ i, distanceSlot (c.2.2 i)

lemma distance_nonneg {n : ℕ} (c : ChargeCode n) : 0 ≤ distanceCode c := by
  apply sum_nonneg
  intro i _
  cases c.2.2 i <;> simp [distanceSlot] <;> positivity

theorem cost_exp {n : ℕ} (hn : 0 < (n:ℝ)) (R : ℝ) (c : ChargeCode n) :
    cost n R (((n:ℝ)^800)⁻¹) c =
      exp (-800*((c.1:ℝ)+1)*log n - distanceCode c/(3*R)) := by
  have g (i : Slot) : residual R i = exp (-(distanceSlot i/(3*R))) := by
    cases i
    · simp [residual,distanceSlot]
    · simp only [residual,distanceSlot,Sum.elim_inr]
      congr 1
      ring
  unfold cost distanceCode
  simp_rw [g]
  rw [← Real.exp_sum,sum_neg_distrib,← sum_div,show ((n:ℝ)^800)⁻¹ = exp (-(800*log n)) by
    rw [exp_neg,show (800:ℝ) = ((800:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hn],
    ← exp_nat_mul,← exp_add,Nat.cast_add,Nat.cast_one]
  congr 1
  ring

/-- Absorb at most three new jumps and two cut pieces per crossing.
The hypotheses on logarithms permit fixed constants of arbitrary size. -/
lemma log_price {N R T k t q U A B : ℝ}
    (hn : 1 ≤ N) (hr : 0 < R) (ht : 1 ≤ T) (tr : 6*R ≤ T)
    (hk : 1 ≤ k) (ht0 : 0 ≤ t) (hq0 : 0 ≤ q) (htk : t ≤ 2*k) (hqk : q ≤ 3*k)
    (hu : 0 ≤ U) (ha : A ≤ N) (hb : B ≤ 20*N) :
    (t+1)*A - 900*k*N + q*B + (U+2*t*(T+1))/T - U/(2*R) ≤
      -800*k*N - U/(3*R) := by
  have tp : 0 < T := by linarith
  have u : U/T ≤ U/(6*R) := div_le_div_of_nonneg_left hu (by positivity) tr
  have d : 2*t*(T+1)/T ≤ 4*t := by
    rw [div_le_iff₀ tp]
    nlinarith
  have a : (t+1)*A ≤ 3*k*N :=
    mul_le_mul_of_nonneg_left ha (by linarith) |>.trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have b : q*B ≤ 3*k*(20*N) :=
    (mul_le_mul_of_nonneg_left hb hq0).trans (mul_le_mul_of_nonneg_right hqk (by linarith))
  rw [add_div U]
  linarith [show U/(6*R)+U/(3*R) = U/(2*R) by ring,
    le_mul_of_one_le_right (show 0 ≤ k by linarith) hn]

#print axioms cost_exp
#print axioms log_price
end LongRunVariance.Symbol

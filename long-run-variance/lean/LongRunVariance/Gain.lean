import LongRunVariance.Tilt

noncomputable section
namespace LongRunVariance.Symbol
open Real Finset

/-- Raising every slot of one piece by the same amount. -/
theorem piece_gain {m : ℕ} (z : Fin m → ℝ) {N L : ℝ} (hn : 0 ≤ N) (h ε : ℝ) :
    ε * (∑ j, edgeScore N L (z j) h) - m*N*ε^2/(2*L^2) ≤
      ∑ j, (logEdge N L (z j) (h+ε) - logEdge N L (z j) h) := by
  calc
    _ = ∑ j, (edgeScore N L (z j) h*ε - N*ε^2/(2*L^2)) := by
      rw [sum_sub_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ _ := sum_le_sum fun j _ => by linarith [(edge_taylor (L := L) hn (z j) h ε).1]

lemma active_gain {T τ a ε : ℝ} (ht : 1 ≤ T) (ha : τ ≤ |a|)
    (h : |ε - (if 0 ≤ a then T else -T)| ≤ 1) :
    (T-1)*τ ≤ ε*a := by
  apply (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht)).trans
  split at h
  · rename_i hp
    rw [abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp h).1]) hp
  · rename_i hp
    rw [abs_of_neg (not_le.mp hp),← neg_mul_eq_mul_neg,← neg_mul]
    exact mul_le_mul_of_nonpos_right (show ε ≤ -(T-1) by linarith [(abs_le.mp h).2]) (not_le.mp hp).le

lemma inactive_gain {τ a ε : ℝ} (ha : |a| ≤ τ) (h : |ε| ≤ 1) :
    -τ ≤ ε*a := by
  have g : |ε*a| ≤ τ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans ha
  exact (abs_le.mp g).1

lemma gain_budget {k n N L T τ : ℝ} (hk : 1 ≤ k) (hn : 0 < n) (hp : 0 ≤ N)
    (ht : 1 ≤ T) (hl : L^2 = n*T^2) (hs : T*τ = 1000*N) (hu : τ ≤ N) :
    900*k*N ≤ k*(T-1)*τ - 2*k*τ - n*N*(T+1)^2/(2*L^2) := by
  have tp : 0 < T := by linarith
  have cb : n*N*(T+1)^2/(2*L^2) ≤ 2*N := by
    rw [hl,div_le_iff₀ (by positivity)]
    have g := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ T+1) (by linarith : T+1 ≤ 2*T) 2)
      (mul_nonneg hn.le hp)
    linarith
  have kp : 0 ≤ k := by linarith
  linarith [congrArg (fun x => k*x) hs,mul_le_mul_of_nonneg_left hu kp,
    le_mul_of_one_le_left hp hk]

#print axioms piece_gain
#print axioms gain_budget
end LongRunVariance.Symbol

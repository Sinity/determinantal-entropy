import LongRunVariance.LogRecurrence

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset

lemma log_term {ε : ℝ} (h : 0 < ε) {n : ℕ} (hn : n < 46) (x : ℝ)
    {i : ℕ} (hi : i < n) {C : ℝ} (c : 0 ≤ C)
    (b : gauge ε x ^ (i+1) * |iteratedDeriv (i+1) (logBase ε) x| ≤ C) :
    gauge ε x ^ (n+1) * |(n.choose i : ℝ) * iteratedDeriv (i+1) (logBase ε) x *
      iteratedDeriv (n-i) (thick ε) x| ≤
      ((n.choose i : ℝ) * C * weightConst) * thick ε x := by
  have p := gauge_pos h x
  have g := thick_weight h (m := n-i-1) (by omega) x
  rw [show n-i-1+1 = n-i by omega] at g
  have q := mul_le_mul b g (mul_nonneg (pow_nonneg p.le _) (abs_nonneg _)) c
  have z := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) (n.choose i))
  rw [abs_mul,abs_mul,Nat.abs_cast,show n+1 = i+1+(n-i) by omega,pow_add]
  convert z using 1 <;> ring

def LogControl (n : ℕ) (C : ℝ) :=
  0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ x : ℝ,
    gauge ε x ^ (n+1) * |iteratedDeriv (n+1) (logBase ε) x| ≤ C

theorem log_bound (n : ℕ) (hn : n < 46) : ∃ C, LogControl n C := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have prev (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (i < n → LogControl i C) := by
      by_cases a : i < n
      · obtain ⟨C,c⟩ := ih i a (by omega)
        exact ⟨C,c.1,fun _ => c⟩
      · exact ⟨0,le_rfl,fun e => (a e).elim⟩
    choose C hc b using prev
    refine ⟨weightConst + ∑ i ∈ range n, (n.choose i : ℝ)*C i*weightConst,?_,?_⟩
    · exact add_nonneg weightConst_pos.le (sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc i)) weightConst_pos.le)
    intro ε h x
    have p := gauge_pos h x
    apply le_of_mul_le_mul_right _ (thick_pos h x)
    rw [mul_assoc,← abs_of_pos (thick_pos h x),← abs_mul,log_recurrence h hn,
      abs_of_pos (thick_pos h x),add_mul,sum_mul]
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg p.le _)).trans
    rw [mul_add]
    apply add_le_add (thick_weight h hn x)
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg p.le _)).trans
    rw [mul_sum]
    exact sum_le_sum fun i hi => log_term h hn x (mem_range.mp hi) (hc i)
      ((b i (mem_range.mp hi)).2 ε h x)

#print axioms log_bound
end
end LongRunVariance.Symbol.Propagation

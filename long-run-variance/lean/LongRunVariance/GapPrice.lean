import LongRunVariance.GapGain
import LongRunVariance.GapLength
import LongRunVariance.SingleCode

namespace LongRunVariance.Symbol
noncomputable section
open Real Finset
variable {n : ℕ} {J : Mask n} {N L T τ η : ℝ}

theorem Gap.improve (g : Gap J) (h : (jumps J).Nonempty) (r : Levels J)
    (s : Fin (n+1) → ℤ) (hn : 1 ≤ N) (ht : 1 ≤ T) (hl : L^2 = (n+1:ℝ)*T^2)
    (hs : T*τ = 1000*N) (hu : τ ≤ N) (ha : τ ≤ |g.score r s N L|) :
    ∃ z : ℤ, halfDistance (g.shift r z s) ≤ T+1 ∧
      900*N ≤ likelihood N L s (g.image r z) - likelihood N L s ⟨⟨J,h⟩,r⟩ := by
  let z := align g.a (shiftLevel T (g.score r s N L) (g.base r s))
  let ε := (doubled z g.a:ℝ)/2 - g.base r s
  have a : |ε| ≤ T+1 ∧ (T-1)*τ ≤ ε*g.score r s N L := align_active g.a ht ha _
  have p : 0 ≤ N := by linarith
  have t : 0 ≤ τ := by
    by_contra! e
    linarith [mul_neg_of_pos_of_neg (by linarith : 0 < T) e]
  refine ⟨z,?_,?_⟩
  · rw [halfDistance,shift,Int.cast_sub,sub_div]
    exact a.1
  apply le_trans _ (g.gain_lower h r s p L z)
  have f := gain_budget (k := 1) le_rfl (by positivity) p ht hl hs hu
  have b : ε^2 ≤ (T+1)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a.1 _
  have c : (n+1:ℝ)*N*ε^2/(2*L^2) ≤ (n+1:ℝ)*N*(T+1)^2/(2*L^2) := by gcongr
  change 900*N ≤ ε*g.score r s N L - (n+1:ℝ)*N*ε^2/(2*L^2)
  linarith only [f,c,a.2,t]

theorem Gap.pay (g : Gap J) (h : (jumps J).Nonempty) (r : Levels J)
    (s : Fin (n+1) → ℤ) (hn : 1 ≤ N) (ht : 1 ≤ T) (he : 0 < η) (hu : η < 1)
    (price : log (T/(η*smallC)) ≤ 20*N) (z : ℤ) (len : halfDistance (g.shift r z s) ≤ T+1)
    (gain : 900*N ≤ likelihood N L s (g.image r z) - likelihood N L s ⟨⟨J,h⟩,r⟩) :
    |comparison η T N L s ⟨⟨J,h⟩,r⟩| ≤ comparison η T N L s (g.image r z)*exp (-800*N) := by
  let y := g.image r z
  let x : Source n := ⟨J,r⟩
  have count : ((inserted x y).card:ℝ) ≤ 1 := by
    exact_mod_cast (insert_count x {g.newSlot} (singleton_nonempty _) (fun _ => z)).trans_eq
      (card_singleton _)
  have q : (inserted x y).card * log (T/(η*smallC)) ≤ 20*N :=
    (mul_le_mul_of_nonneg_left price (by positivity)).trans (mul_le_of_le_one_left (by linarith) count)
  have d : 2*halfDistance (g.shift r z s)/T ≤ 4 := by
    rw [div_le_iff₀ (by linarith : 0 < T)]
    linarith
  have p : Preserves x y := insert_preserves _ _ _ _
  have b := compare_jumps he hu ht x y p (rise J s r) (rise y.1.val s y.2)
  have pos (K : Mask n) (w : Fin (n+1) → ℤ) : 0 ≤ broadProduct η T K w :=
    prod_nonneg fun _ _ => (component_positive he hu ht _ _).le
  rw [comparison_eq,comparison_eq,abs_of_nonneg (mul_nonneg (pos _ _) (exp_pos _).le)]
  apply (mul_le_mul_of_nonneg_right b (exp_pos _).le).trans
  rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (pos _ _)
  rw [exp_le_exp]
  have e : (∑ i, changeLength x y (rise J s r) (rise y.1.val s y.2) i) =
      2*halfDistance (g.shift r z s) := g.length r z s
  rw [e]
  linarith only [q,d,gain,hn]

#print axioms Gap.pay
end
end LongRunVariance.Symbol

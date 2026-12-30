import LongRunVariance.CutSlots
import LongRunVariance.CountCuts

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset

def motion (w : ℕ → ℝ) (b m : ℕ) :=
  ∑ i ∈ range m, |w (b+i+1) - w (b+i)|

lemma motion_add (w : ℕ → ℝ) (b m k : ℕ) :
    motion w b (m+k) = motion w b m + motion w (b+m) k := by
  simp only [motion,sum_range_add,Nat.add_assoc]

lemma motion_flat (w : ℕ → ℝ) {b m : ℕ} (hm : 0 < m) (x : ℝ)
    (e : ∀ i < m, w (b+i+1) = x) : motion w b m = |x-w b| ∧ w (b+m) = x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  constructor
  · rw [motion,sum_range_succ']
    have a (i) (hi : i ∈ range k) : w (b+(i+1)+1) = x := e _ (Nat.succ_lt_succ (mem_range.mp hi))
    have c (i) (hi : i ∈ range k) : w (b+(i+1)) = x := by
      rw [← Nat.add_assoc]
      exact e _ (by have := mem_range.mp hi; omega)
    rw [sum_eq_zero (fun i hi => by rw [a i hi,c i hi,sub_self,abs_zero]),zero_add,e 0 (by omega)]
    simp
  · rw [Nat.add_succ]
    exact e _ (by omega)

lemma motion_pay {w : ℕ → ℝ} {b m : ℕ} (hm : 0 < m) (u d x B : ℝ)
    (e : ∀ i < m, w (b+i+1) = x) (h : |x-u| ≤ B) :
    motion w b m + |w (b+m)-(u+d)| ≤ |w b-u| + |d| + 2*B := by
  obtain ⟨a,c⟩ := motion_flat w hm x e
  rw [a,c]
  have g := abs_sub_le x u (w b)
  rw [abs_sub_comm u (w b)] at g
  have q := abs_sub_le x u (u+d)
  rw [show u-(u+d) = -d by ring,abs_neg] at q
  linarith

#print axioms motion_pay
end
end LongRunVariance.Symbol.Propagation

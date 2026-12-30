import LongRunVariance.RecordGain

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {R N L T : ℝ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}

theorem assigned_gain (hr : 0 < R) (hn : 0 ≤ N) (ht : 1 ≤ T)
    (hs : T*(1/(100*R)) = 1000*N) (hu : 1/(100*R) ≤ N)
    (hl : L^2 = (n+1:ℝ)*T^2) (h : (jumps J).Nonempty)
    (p : Grouping R N L s r) (y : Label n) (pres : Preserves ⟨J,r⟩ y) (fit : Fits T p y) :
    900*totalActive (recordCode hr p)*N ≤ Symbol.likelihood N L s y - recordBase p h := by
  have a := sum_le_sum (s := univ) (fun j _ => slot_gain hr hn ht hs hu hl p y fit j)
  rw [← sum_mul,← Finset.mul_sum,← Nat.cast_sum,sum_sub_distrib] at a
  rw [(slot_counts hr p).1,recordBase]
  linarith [gain_identity N L s h y pres]

#print axioms assigned_gain
end
end LongRunVariance.Symbol.Propagation

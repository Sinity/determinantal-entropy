import LongRunVariance.UnitRate

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

theorem piece_rate {t m : ℕ} (ht : 0 < (t:ℝ)) (hm : m ≤ t)
    {D J N R T L : ℝ} (hd : 0 ≤ D) (hj : 0 ≤ J)
    (hn : 1 ≤ N) (he : N = log t) (hr : 0 < R)
    (hT : T = 100000*R*N) (hl : L^2 = t*T^2) (lp : 0 < L) :
    let C := exp (D/t)
    let H := exp D
    let ε := J/((t:ℝ)*R^2)
    runLoss m C ε R (400*N*R) N L ≤ m*freePrice H ε (((t:ℝ)^100)⁻¹) ∧
    replacementLoss m C R N L ≤ m*stepPrice H N R L := by
  intro C H ε
  have g : C^m ≤ H := run_power ht hm hd
  have p := (broad_tails ht (show (m:ℝ) ≤ t by exact_mod_cast hm) hn he hr hT hl).1
  have a : 0 ≤ ε := by unfold ε; positivity
  have c : 0 ≤ C := by unfold C; positivity
  have n : 0 ≤ N := by linarith
  constructor
  · unfold runLoss loss freePrice
    apply le_trans (b := m*ε*H+(H+1)*(m*(2*((t:ℝ)^100)⁻¹)))
    · gcongr
    · exact le_of_eq (by ring)
  · unfold replacementLoss stepPrice
    apply le_trans (b := 62208*H*m*N*R^4/L^3)
    · gcongr
    · exact le_of_eq (by ring)

#print axioms piece_rate
end
end LongRunVariance.Symbol.Propagation

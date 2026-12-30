import LongRunVariance.PairLower

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Set
variable {a δ s t : ℝ}

theorem power_lower (ha : 0 < a) (f : Wave) (h : ∀ x, 0 ≤ (f x).re)
    (hd : 0 ≤ δ) (hu : 4*δ ≤ a) (m : ℕ) (b : |s-t| ≤ (m+1:ℝ)*(a-3*δ)) :
    δ^(2*m+1)*localMass f s δ ≤ ((drawPair ha ^ (m+1)) f (turn t)).re := by
  induction m generalizing t with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul] at b
    simpa using pair_cover ha f h hd (by linarith) b
  | succ m ih =>
    have u : δ ≤ (m+1:ℝ)*(a-3*δ) :=
      (show δ ≤ a-3*δ by linarith).trans (le_mul_of_one_le_left (by linarith) (by simp))
    rw [Nat.cast_succ,add_mul,one_mul] at b
    obtain ⟨l,r,hl,hl',hr,hr',e⟩ := windows_exist hd (by linarith) u b
    rw [pow_succ' (drawPair ha) (m.succ),show 2*m.succ+1 = 2*m+1+2 by omega,
      pow_add,pow_two,show ∀ x y : ℝ, x*(δ*δ)*y = δ*(δ*(x*y)) by intros; ring]
    exact pair_window ha ((drawPair ha ^ (m+1)) f) (repeat_nonneg ha _ _ h) hd hl hl' hr hr'
      (fun x hx y hy => ih (e x hx y hy))

theorem density_window (ha : 0 < a) (f : Wave) (h : ∀ x, 0 ≤ (f x).re)
    (hd : 0 ≤ δ) (hu : 4*δ ≤ a) (b : |s| ≤ 24*(a-3*δ)) :
    δ^47*localMass f s δ ≤ (coeff 0 (f*densityWave a)).re := by
  rw [← density_identity ha,show (0:Torus) = turn 0 by simp [turn]]
  exact power_lower ha f h hd hu 23 (by norm_num; exact b)

#print axioms density_window
end
end LongRunVariance.Symbol.Propagation

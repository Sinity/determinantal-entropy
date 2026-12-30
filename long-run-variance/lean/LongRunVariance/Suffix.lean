import LongRunVariance.PathTilt

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ}

lemma path_suffix (N L : ℝ) (s : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    tilt (pathScore N L s) i = suffixScore N L (observed s) i := by
  have eq : Ici i = univ.filter (i ≤ ·) := by ext; simp
  rw [tilt,eq,sum_filter,Fin.sum_univ_castSucc,suffixScore,sum_filter]
  simp [pathScore]

lemma path_control {R : ℝ} (hr : 0 < R) (N L : ℝ) (s : Fin (n+1) → ℤ)
    (good : ∀ i, |suffixScore N L (observed s) i| ≤ 2*(1/(100*R))) (i : Fin (n+1)) :
    |tilt (pathScore N L s) i| ≤ 1/(4*R) := by
  rw [path_suffix]
  apply (good i).trans
  field_simp
  <;> norm_num

#print axioms path_control
end
end LongRunVariance.Symbol.Propagation

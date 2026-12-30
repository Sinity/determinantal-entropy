import LongRunVariance.LatticeRaw

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def latticeFactor (R : ℝ) (z : ℂ) := latticeRaw R z / latticeRaw R 0

def latticeCost (R : ℝ) := 8*exp (-(R/8))

lemma latticeCost_pos (R : ℝ) : 0 < latticeCost R := by unfold latticeCost; positivity

lemma lattice_zero_bound {R : ℝ} (hr : 1 ≤ R) :
    ‖latticeRaw R 0-1‖ ≤ 2*exp (-(R/8)) := by
  have p := zero_lt_one.trans_le hr
  exact latticeRaw_dist hr (by simp; positivity) (by simp)

lemma lattice_den {R : ℝ} (hr : 1 ≤ R) (h : latticeCost R ≤ 1) :
    1/2 ≤ ‖latticeRaw R 0‖ := by
  have g := abs_norm_sub_norm_le (latticeRaw R 0) 1
  rw [norm_one] at g
  unfold latticeCost at h
  linarith [(abs_le.mp (g.trans (lattice_zero_bound hr))).1]

lemma lattice_ne {R : ℝ} (hr : 1 ≤ R) (h : latticeCost R ≤ 1) : latticeRaw R 0 ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (lattice_den hr h))

theorem lattice_dist {R : ℝ} (hr : 1 ≤ R) (h : latticeCost R ≤ 1)
    {z : ℂ} (hz : |z.im| ≤ 2/R) (u : |z.re| ≤ 2) :
    ‖latticeFactor R z - 1‖ ≤ latticeCost R := by
  rw [latticeFactor,div_sub_one (lattice_ne hr h),norm_div,
    div_le_iff₀ (norm_pos_iff.mpr (lattice_ne hr h))]
  apply (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans
  rw [norm_sub_rev (1:ℂ)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (lattice_den hr h) (latticeCost_pos R).le)
  unfold latticeCost
  linarith [latticeRaw_dist hr hz u,lattice_zero_bound hr]

theorem lattice_norm {R : ℝ} (hr : 1 ≤ R) (h : latticeCost R ≤ 1)
    {z : ℂ} (hz : |z.im| ≤ 2/R) : ‖latticeFactor R z‖ ≤ 1+latticeCost R := by
  rw [latticeFactor,norm_div,div_le_iff₀ (norm_pos_iff.mpr (lattice_ne hr h)),add_mul,one_mul]
  have g := abs_norm_sub_norm_le (latticeRaw R 0) 1
  rw [norm_one] at g
  have b := mul_le_mul_of_nonneg_left (lattice_den hr h) (latticeCost_pos R).le
  apply (latticeRaw_norm hr hz).trans
  unfold latticeCost at *
  linarith [(abs_le.mp (g.trans (lattice_zero_bound hr))).1,exp_pos (-(R/8))]

#print axioms lattice_dist
#print axioms lattice_norm
end
end LongRunVariance.Symbol.Propagation

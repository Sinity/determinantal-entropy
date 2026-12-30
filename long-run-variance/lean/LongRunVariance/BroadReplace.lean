import LongRunVariance.PairTest

namespace LongRunVariance.Symbol
noncomputable section
open Real

def ratio (x : ℝ) (y : ℤ → ℤ → ℝ) (i j : ℤ) := smooth (x+y i j) / smooth x

lemma ratio_bound {T : ℝ} (x : ℝ) {y : ℤ → ℤ → ℝ}
    (hy : ∀ i j, |y i j| ≤ (radius i+radius j)/T) (i j : ℤ) :
    |ratio x y i j| ≤ 1*exp (2*((radius i+radius j)/T)) := by
  rw [ratio,abs_of_pos (div_pos (smooth_pos _) (smooth_pos _)),one_mul]
  have e := smooth_compare (x+y i j) x
  rw [add_sub_cancel_left] at e
  exact ((div_le_iff₀ (smooth_pos _)).mpr e).trans
    (exp_le_exp.mpr (by linarith [hy i j,abs_nonneg (y i j)]))

def broadTest (f g : ℤ → ℂ) (x : ℝ) (y : ℤ → ℤ → ℝ) :=
  ∑' p, testTerm f g (ratio x y) p

theorem broad_replace {R T A B D E : ℝ} (hr : 1 ≤ R) (ht : 16*R ≤ T)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) (he : 0 ≤ E)
    {f g f' g' : ℤ → ℂ} (hf : TestTail R A f') (hg : TestTail R B g)
    (df : TestTail R D (f-f')) (dg : TestTail R E (g-g'))
    (x : ℝ) (y : ℤ → ℤ → ℝ) (hy : ∀ i j, |y i j| ≤ (radius i+radius j)/T)
    (s : Summable (testTerm f g (ratio x y))) (t : Summable (testTerm f' g' (ratio x y))) :
    ‖broadTest f g x y - broadTest f' g' x y‖ ≤ (D*B+A*E)*(34*R)^2 := by
  obtain ⟨a,u⟩ := test_bound hr ht hd hb zero_le_one df hg (ratio_bound x hy)
  obtain ⟨b,v⟩ := test_bound hr ht ha he zero_le_one hf dg (ratio_bound x hy)
  have e : broadTest f g x y - broadTest f' g' x y =
      (∑' p, testTerm (f-f') g (ratio x y) p) + ∑' p, testTerm f' (g-g') (ratio x y) p := by
    rw [broadTest,broadTest,← s.tsum_sub t,← a.tsum_add b]
    apply tsum_congr
    intro p
    simp only [testTerm,Pi.sub_apply]
    ring
  rw [e]
  exact (norm_add_le _ _).trans ((add_le_add u v).trans_eq (by ring))

#print axioms broad_replace
end
end LongRunVariance.Symbol

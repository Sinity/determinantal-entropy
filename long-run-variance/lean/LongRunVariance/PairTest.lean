import LongRunVariance.PairDecay
import LongRunVariance.Discard

namespace LongRunVariance.Symbol
noncomputable section
open Real

def TestTail (R C : ℝ) (f : ℤ → ℂ) :=
  ∀ i, ‖f i‖ ≤ C * exp (-radius i/(4*R))

def testTerm (f g : ℤ → ℂ) (w : ℤ → ℤ → ℝ) (p : ℤ × ℤ) :=
  f p.1 * g p.2 * (w p.1 p.2:ℂ)

lemma join_decay {R T : ℝ} (hr : 0 < R) (ht : 16*R ≤ T) (i j : ℤ) :
    exp (-radius i/(4*R))*exp (-radius j/(4*R))*exp (2*((radius i+radius j)/T)) ≤
      decay R i * decay R j := by
  rw [decay,decay,← exp_add,← exp_add,← exp_add,exp_le_exp]
  have x := div_le_div_of_nonneg_left (show 0 ≤ radius i+radius j from
    add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity) ht
  linarith [show -radius i/(4*R)+ -radius j/(4*R)+2*((radius i+radius j)/(16*R)) =
    -radius i/(8*R)+ -radius j/(8*R) by ring]

theorem test_bound {R T A B D : ℝ} (hr : 1 ≤ R) (ht : 16*R ≤ T)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D)
    {f g : ℤ → ℂ} (hf : TestTail R A f) (hg : TestTail R B g) {w : ℤ → ℤ → ℝ}
    (hw : ∀ i j, |w i j| ≤ D*exp (2*((radius i+radius j)/T))) :
    Summable (testTerm f g w) ∧ ‖∑' p, testTerm f g w p‖ ≤ A*B*D*(34*R)^2 := by
  apply pair_decay hr (by positivity)
  intro i j
  simp only [testTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul (mul_le_mul (hf i) (hg j) (norm_nonneg _) (by positivity))
    (hw i j) (abs_nonneg _) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left (join_decay (by linarith : 0 < R) ht i j)
    (by positivity : 0 ≤ A*B*D)]

theorem discarded_test {R T A B : ℝ} (hr : 1 ≤ R) (ht : 16*R ≤ T)
    (ha : 0 ≤ A) (hb : 0 ≤ B) {f g : ℤ → ℂ} (hf : TestTail R A f) (hg : TestTail R B g)
    (x K : ℝ) (y : ℤ → ℤ → ℝ) (hy : ∀ i j, |y i j| ≤ (radius i+radius j)/T) :
    ‖∑' p, testTerm f g (fun i j => discarded x (y i j) K) p‖ ≤
      A*B*(discardC*exp (-K))*(34*R)^2 := by
  refine (test_bound hr ht ha hb (mul_nonneg discardC_nonneg (exp_pos _).le) hf hg ?_).2
  intro i j
  rw [abs_of_nonneg (discarded_nonneg _ _ _),mul_assoc,← exp_add]
  exact (discarded_bound _ _ _).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith [hy i j])) discardC_nonneg)

#print axioms discarded_test
end
end LongRunVariance.Symbol

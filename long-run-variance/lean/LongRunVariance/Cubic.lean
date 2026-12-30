import LongRunVariance.Curvature

noncomputable section
namespace LongRunVariance.Symbol
open Real

lemma increment {f g : ℝ → ℝ} (h : ∀ z, HasDerivAt f (g z) z) (x y : ℝ) :
    ∃ z, |z-x| ≤ |y-x| ∧ f y - f x = g z * (y-x) := by
  have c : Continuous f := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  rcases lt_trichotomy x y with l|rfl|l
  · obtain ⟨z,⟨a,b⟩,e⟩ := exists_hasDerivAt_eq_slope f g l c.continuousOn (fun u _ => h u)
    exact ⟨z,by rw [abs_of_pos (sub_pos.mpr a),abs_of_pos (sub_pos.mpr l)]; linarith,
      (eq_div_iff (sub_pos.mpr l).ne').mp e |>.symm⟩
  · exact ⟨x,le_rfl,by simp⟩
  · obtain ⟨z,⟨a,b⟩,e⟩ := exists_hasDerivAt_eq_slope f g l c.continuousOn (fun u _ => h u)
    refine ⟨z,?_,?_⟩
    · rw [abs_of_neg (sub_neg.mpr b),abs_of_neg (sub_neg.mpr l)]; linarith
    · linarith [(eq_div_iff (sub_pos.mpr l).ne').mp e]

lemma curve_diff (x y : ℝ) : |curve y - curve x| ≤ 2*|y-x| := by
  obtain ⟨z,_,e⟩ := increment curve_deriv x y
  rw [e,abs_mul,← (curve_deriv z).deriv]
  exact mul_le_mul_of_nonneg_right (curve_speed z) (abs_nonneg _)

lemma score_diff (x y : ℝ) :
    |score y - score x - curve x * (y-x)| ≤ 2*|y-x|^2 := by
  obtain ⟨z,hz,e⟩ := increment score_deriv x y
  rw [e,← sub_mul,abs_mul,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((curve_diff x z).trans (by linarith)) (abs_nonneg _)

theorem cubic (x y : ℝ) :
    |potential y - potential x - score x*(y-x) - curve x*(y-x)^2/2| ≤ 2*|y-x|^3 := by
  let f (z : ℝ) := potential z - score x*(z-x) - curve x*(z-x)^2/2
  have d (z : ℝ) : HasDerivAt f (score z - score x - curve x*(z-x)) z := by
    have q := (hasDerivAt_id' z).sub_const x
    convert ((potential_deriv z).sub (q.const_mul (score x))).sub
      (((q.pow 2).const_mul (curve x)).div_const 2) using 1
    norm_num
    <;> ring
  obtain ⟨z,hz,e⟩ := increment d x y
  have g : potential y - potential x - score x*(y-x) - curve x*(y-x)^2/2 = f y - f x := by
    unfold f; ring
  rw [g,e,abs_mul,pow_succ _ 2,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((score_diff x z).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz 2) (by norm_num))) (abs_nonneg _)

lemma exp_distance {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |exp y-exp x| ≤ |y-x| := by
  have g {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ a) : exp a - exp b ≤ a-b := by
    have e := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
    rw [← exp_add,show a+(b-a) = b by ring] at e
    nlinarith [exp_le_one_iff.mpr ha]
  rcases le_total x y with l|l
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr l)),abs_of_nonneg (sub_nonneg.mpr l)]
    exact g hy l
  · rw [abs_sub_comm,abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr l)),
      abs_of_nonneg (sub_nonneg.mpr l)]
    exact g hx l

#print axioms cubic
#print axioms exp_distance
end LongRunVariance.Symbol

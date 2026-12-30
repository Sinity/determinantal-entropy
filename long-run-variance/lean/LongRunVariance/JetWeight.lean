import LongRunVariance.JetScale

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def reach := 1+1/lowerTarget
def weightConst := edgeConst*reach^47

lemma reach_ge : 1 ≤ reach := by
  have g := lowerTarget_pos
  exact le_add_of_nonneg_right (by positivity)

lemma weightConst_pos : 0 < weightConst := by
  have g := edgeConst_pos
  have h : 0 < reach := lt_of_lt_of_le zero_lt_one reach_ge
  unfold weightConst
  positivity

lemma reach_bound {r t : ℝ} (hr : 0 < r) (ht : |t| < 1) (h : baseValue t ≤ r^47) :
    1-|t| ≤ reach*r := by
  have a := lowerTarget_pos
  have p := reach_ge
  have pr : 0 < reach := lt_of_lt_of_le zero_lt_one p
  have g : 1 ≤ reach^47*lowerTarget := by
    have e : 1/lowerTarget ≤ reach := by unfold reach; linarith
    exact (div_le_iff₀ a).mp (e.trans (le_self_pow₀ p (by norm_num)))
  have b := target_lower ht
  rw [baseValue,angleJet_start] at h
  apply le_of_pow_le_pow_left₀ (by norm_num : (47:ℕ) ≠ 0) (by positivity : 0 ≤ reach*r)
  rw [mul_pow]
  calc
    _ ≤ reach^47*lowerTarget*(1-|t|)^47 :=
      le_mul_of_one_le_left (pow_nonneg (sub_nonneg.mpr ht.le) _) g
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (b.trans h) (by positivity)

theorem jet_weight {r : ℝ} (hr : 0 < r) (t : ℝ) (h : baseValue t ≤ r^47)
    {m : ℕ} (hm : m ≤ 46) : ‖angleJet m t‖ ≤ weightConst*r^(47-m) := by
  have g := edgeConst_pos
  obtain ⟨y,hy,e⟩ := representative t
  rw [← e m hm]
  rcases lt_or_ge |y| 1 with a|a
  · have b : baseValue y ≤ r^47 := by rw [baseValue,e 0 (by decide)]; exact h
    have w := reach_bound hr a b
    apply (jet_edge m hm y a.le).trans
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr a.le) w (47-m)) g.le).trans
    rw [mul_pow,← mul_assoc,weightConst]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le _)
    apply mul_le_mul_of_nonneg_left _ g.le
    apply pow_le_pow_right₀
    · exact reach_ge
    · omega
  · rw [jet_closed_off hm a hy,norm_zero]
    exact mul_nonneg weightConst_pos.le (pow_nonneg hr.le _)

#print axioms jet_weight
end
end LongRunVariance.Symbol.Propagation

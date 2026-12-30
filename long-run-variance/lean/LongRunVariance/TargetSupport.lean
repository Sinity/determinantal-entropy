import LongRunVariance.ArcSupport

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Set

lemma turn_injective {x y : ℝ} (h : |x-y| < 2*π) (e : turn x = turn y) : x = y := by
  have a : ∃ k : ℤ, k • (1:ℝ) = x/(2*π)-y/(2*π) := by
    rw [← AddCircle.coe_eq_zero_iff,AddCircle.coe_sub,sub_eq_zero]
    exact e
  obtain ⟨k,b⟩ := a
  rw [zsmul_eq_mul,mul_one,← sub_div] at b
  have g : |(k:ℝ)| < 1 := by
    rw [b,abs_div,abs_of_pos (by positivity : 0 < 2*π),div_lt_one (by positivity)]
    exact h
  have w : |k| < 1 := by exact_mod_cast g
  have z : k = 0 := by have := abs_lt.mp w; omega
  rw [z,Int.cast_zero,eq_comm,div_eq_zero_iff] at b
  exact sub_eq_zero.mp (b.resolve_right (by positivity))

theorem target_outside {t : ℝ} (a : |t| ≤ π) (b : 1 < |t|) :
    targetWave (1/24) (angle t) = 0 := by
  apply target_support (by norm_num)
  rintro ⟨y,hy,e⟩
  have u : |y| ≤ 1 := by norm_num at hy; exact abs_le.mpr hy
  have q : |y-t| < 2*π := (abs_sub _ _).trans_lt (by linarith [Real.two_le_pi])
  exact b.not_ge ((turn_injective q e) ▸ u)

#print axioms target_outside
end
end LongRunVariance.Symbol.Propagation

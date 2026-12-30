import LongRunVariance.Draw
import LongRunVariance.TargetShape

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
open scoped ComplexConjugate
variable {a : ℝ}

lemma character_sum (j : ℤ) (x y : Torus) :
    AddCircle.fourier j (x+y) = AddCircle.fourier j x * AddCircle.fourier j y := by
  rw [AddCircle.fourier_apply,AddCircle.fourier_apply,AddCircle.fourier_apply,
    smul_add,AddCircle.toCircle_add,Circle.coe_mul]

lemma draw_character (ha : 0 < a) (d : ℝ) (j k : ℤ) (e : d*j = -(k:ℝ)) :
    draw ha d (AddCircle.fourier j) = atom a k • AddCircle.fourier j := by
  ext1 x
  change (∫ u in (0:ℝ)..a, drawTerm d (AddCircle.fourier j) x u) =
    atom a k * AddCircle.fourier j x
  rw [← atom_integral,← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro u _
  rw [drawTerm,character_sum,turn_character,show d*u*j = -u*k by
    rw [mul_right_comm,e]; ring]
  ring

def drawPair (ha : 0 < a) := (draw ha (-1)).comp (draw ha 1)

lemma pair_character (ha : 0 < a) (j : ℤ) :
    drawPair ha (AddCircle.fourier j) = (‖atom a j‖^2:ℂ) • AddCircle.fourier j := by
  rw [drawPair,ContinuousLinearMap.comp_apply,draw_character ha 1 j (-j) (by simp),
    map_smul,draw_character ha (-1) j j (by simp),smul_smul,atom_neg,mul_comm,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]

lemma repeat_character (ha : 0 < a) (m : ℕ) (j : ℤ) :
    (drawPair ha ^ m) (AddCircle.fourier j) = (‖atom a j‖^(2*m):ℂ) • AddCircle.fourier j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change drawPair ha ((drawPair ha ^ m) (AddCircle.fourier j)) = _
    rw [ih,map_smul,pair_character,smul_smul,
      Nat.mul_succ,pow_add]

#print axioms repeat_character
end
end LongRunVariance.Symbol.Propagation

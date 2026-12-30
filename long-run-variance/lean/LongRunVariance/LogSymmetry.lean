import LongRunVariance.LogShift

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory
open scoped ComplexConjugate

lemma base_even (x : ℝ) : baseValue (-x) = baseValue x := by
  have g : angle (-x) = -angle x := by rw [angle,angle,neg_div,AddCircle.coe_neg]
  rw [baseValue,baseValue,angleJet_start,angleJet_start,g,target_symmetric (by norm_num)]

theorem analyticLog_even (R : ℝ) (z : ℂ) : analyticLog R (-z) = analyticLog R z := by
  unfold analyticLog logSmooth
  rw [mul_neg,← integral_neg_eq_self (fun v => bell (-((R:ℂ)*z)) v * logDraw R 0 0 v)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  have e : (-v:ℂ) - -((R:ℂ)*z) = -((v:ℂ)-R*z) := by ring
  simp only [bell,Complex.ofReal_neg,e,neg_sq,logDraw,iteratedDeriv_zero,zero_add,
    neg_div,logBase,thick,base_even]

theorem analyticLog_conj (R : ℝ) (z : ℂ) :
    analyticLog R (conj z) = conj (analyticLog R z) := by
  unfold analyticLog logSmooth
  rw [← integral_conj]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  simp only [bell,logDraw,map_mul,map_div₀,map_sub,map_neg,map_pow,Complex.conj_ofReal,
    ← Complex.exp_conj]

#print axioms analyticLog_even
#print axioms analyticLog_conj
end
end LongRunVariance.Symbol.Propagation

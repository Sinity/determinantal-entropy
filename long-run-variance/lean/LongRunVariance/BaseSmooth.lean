import LongRunVariance.JetScale
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def baseJet (m : ℕ) (x : ℝ) := (1/(4*π))^m*(angleJet m x).re

lemma baseJet_cont (m : ℕ) : Continuous (baseJet m) :=
  continuous_const.mul (Complex.continuous_re.comp (angleJet_cont m))

lemma baseJet_deriv {m : ℕ} (hm : m < 46) (x : ℝ) :
    HasDerivAt (baseJet m) (baseJet (m+1) x) x := by
  have g := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (angleJet_deriv hm x)
  have h := g.const_mul ((1/(4*π))^m)
  simpa only [baseJet,Function.comp_def,Complex.reCLM_apply,Complex.smul_re,smul_eq_mul,
    pow_succ,mul_assoc] using! h

lemma base_iter {m : ℕ} (hm : m ≤ 46) : iteratedDeriv m baseValue = baseJet m := by
  induction m with
  | zero => ext; simp [baseJet,baseValue]
  | succ m ih =>
    rw [iteratedDeriv_succ,ih (by omega)]
    exact funext fun x => (baseJet_deriv hm x).deriv

theorem base_smooth : ContDiff ℝ 46 baseValue := by
  apply (contDiff_nat_iff_iteratedDeriv (n := 46)).mpr
  constructor
  · intro m hm
    rw [base_iter hm]
    exact baseJet_cont m
  · intro m hm
    rw [base_iter hm.le]
    exact fun x => (baseJet_deriv hm x).differentiableAt

#print axioms base_smooth
end
end LongRunVariance.Symbol.Propagation

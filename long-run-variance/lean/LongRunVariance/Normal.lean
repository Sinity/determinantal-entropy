import LongRunVariance.Average
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset
open scoped NNReal
variable {m : ℕ}

def normals (v : Fin m → ℝ≥0) : Measure (Fin m → ℝ) :=
  Measure.pi (fun i => gaussianReal 0 (v i))

instance normals_prob (v : Fin m → ℝ≥0) : IsProbabilityMeasure (normals v) := by
  unfold normals
  infer_instance

lemma normal_phase (q : ℝ≥0) (t : ℝ) :
    (∫ x, phase (x*t) ∂gaussianReal 0 q) = (exp (-(q:ℝ)*t^2/2):ℂ) := by
  have e : (fun x : ℝ => phase (x*t)) =
      (fun x : ℝ => Complex.exp ((t:ℂ)*(x:ℂ)*Complex.I)) := by
    funext x
    simp [phase,mul_comm x t]
  rw [e,← charFun_apply_real,charFun_gaussianReal,Complex.ofReal_exp]
  simp only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_zero,Complex.ofReal_ofNat]
  congr 1
  ring

lemma normal_product (q : Fin m → ℝ≥0) (v : Fin m → ℤ) :
    (∫ ξ, phase (argument v ξ) ∂normals q) =
      ∏ i, (exp (-(q i:ℝ)*(((partialSums v i:ℤ):ℝ)/2)^2/2):ℂ) := by
  let f (i : Fin m) (x : ℝ) := phase (x*(((partialSums v i:ℤ):ℝ)/2))
  have e (ξ : Fin m → ℝ) : phase (argument v ξ) = ∏ i, f i (ξ i) := by
    simp only [argument,f,phase,← Complex.exp_sum,← sum_mul,← Complex.ofReal_sum,mul_div_assoc]
  simp_rw [e]
  rw [normals,integral_fintype_prod_eq_prod f]
  exact prod_congr rfl fun i _ => normal_phase _ _

theorem normal_average (ls : Fin m → Layer) (q : Fin m → ℝ≥0)
    (diag : ∀ i j, (ls i).diagonal j = (exp (-(q i:ℝ)*((j:ℝ)/2)^2/2):ℂ)) (j : ℤ) :
    (∫ ξ, frequency ls j ξ ∂normals q) = propagate (pointMass 0) (List.ofFn ls) j := by
  apply averaged_coefficient
  intro v
  simp_rw [diag]
  exact normal_product q v

#print axioms normal_average
end
end LongRunVariance.Symbol.Propagation

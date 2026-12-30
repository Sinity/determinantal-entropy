import LongRunVariance.Normal

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset
open scoped NNReal
variable {m : ℕ}

lemma normal_exp (q : ℝ≥0) (t : ℝ) :
    (∫ x, exp (t*x) ∂gaussianReal 0 q) = exp ((q:ℝ)*t^2/2) := by
  simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := q)) t

lemma suffix_mgf (q : Fin m → ℝ≥0) (i : Fin m) (t : ℝ) :
    (∫ ξ, exp (t*tilt ξ i) ∂normals q) =
      exp ((∑ j ∈ Ici i, (q j:ℝ))*t^2/2) := by
  let f (j : Fin m) (x : ℝ) := exp ((if i ≤ j then t else 0)*x)
  have e (ξ : Fin m → ℝ) : exp (t*tilt ξ i) = ∏ j, f j (ξ j) := by
    have eq : Ici i = univ.filter (i ≤ ·) := by ext; simp
    simp only [f,tilt,eq,sum_filter,mul_sum,← exp_sum,ite_mul,mul_ite,mul_zero,zero_mul]
  simp_rw [e]
  rw [normals,integral_fintype_prod_eq_prod f]
  unfold f
  simp_rw [normal_exp]
  rw [← exp_sum,show Ici i = univ.filter (i ≤ ·) by ext; simp,sum_filter,sum_mul,sum_div]
  congr 1
  apply sum_congr rfl
  intro j _
  split <;> simp

lemma suffix_integrable (q : Fin m → ℝ≥0) (i : Fin m) (t : ℝ) :
    Integrable (fun ξ => exp (t*tilt ξ i)) (normals q) := by
  by_contra h
  have g := suffix_mgf q i t
  rw [integral_undef h] at g
  exact (exp_pos _).ne g

def excess (b R : ℝ) (ξ : Fin m → ℝ) (i : Fin m) :=
  exp (-b/R)*(exp (b*tilt ξ i) + exp ((-b)*tilt ξ i))

lemma excess_int (q : Fin m → ℝ≥0) (b R : ℝ) (i : Fin m) :
    Integrable (fun ξ => excess b R ξ i) (normals q) :=
  ((suffix_integrable q i b).add (suffix_integrable q i (-b))).const_mul _

lemma excess_mean (q : Fin m → ℝ≥0) {V : ℝ} (v : ∑ i, (q i:ℝ) ≤ V)
    (b R : ℝ) (i : Fin m) :
    (∫ ξ, excess b R ξ i ∂normals q) ≤ 2*exp (-b/R+V*b^2/2) := by
  have g := (sum_le_sum_of_subset_of_nonneg (subset_univ (Ici i))
    (fun j _ _ => (q j).coe_nonneg)).trans v
  unfold excess
  rw [integral_const_mul,integral_add (suffix_integrable q i b) (suffix_integrable q i (-b)),
    suffix_mgf,suffix_mgf,neg_sq,exp_add]
  have h := exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right g (sq_nonneg b)) (by norm_num : (0:ℝ) ≤ 2))
  linarith [mul_le_mul_of_nonneg_left h (exp_pos (-b/R)).le]

#print axioms excess_mean
end
end LongRunVariance.Symbol.Propagation

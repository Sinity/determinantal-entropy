import LongRunVariance.ProductIdentity

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def shifts {n : ℕ} (θ u : Fin n → ℝ) (i : Fin n) : ℂ := u i-θ i*Complex.I

lemma shifts_box {n : ℕ} {R : ℝ} {θ u : Fin n → ℝ} (a : ∀ i, |θ i| ≤ 1/R)
    (b : ∀ i, |u i| ≤ 1/R) : shiftBox R (shifts θ u) := by
  intro i
  simpa [shifts] using And.intro (b i) (a i)

lemma rotate_series {a : ℤ → ℂ} (ha : Summable a) (u t : ℝ) :
    series (fun j => a j * phase (u*((j:ℝ)/2))) (angle t) =
      series a (angle (t+u)) := by
  have g : Summable (fun j => a j * phase (u*((j:ℝ)/2))) := by
    apply Summable.of_norm
    simp_rw [norm_mul,phase_norm,mul_one]
    exact ha.norm
  rw [eval_series g,eval_series ha]
  apply tsum_congr
  intro j
  rw [angle_character,angle_character,add_mul,phase_add]
  ring

lemma product_evaluation {n : ℕ} {R V : ℝ} (h : LineBound n R V) {θ u : Fin n → ℝ}
    (a : ∀ i, |θ i| ≤ 1/R) (t : ℝ) :
    productWave (stepMass h.scale.large n) θ u (angle t) = shiftedProduct R (shifts θ u) t := by
  rw [productWave,ContinuousMap.prod_apply,shiftedProduct]
  apply Finset.prod_congr rfl
  intro i _
  rw [rotate_series (h.finite (a i)),h.evaluate (a i),Complex.ofReal_add,shifts,add_sub_assoc]

#print axioms product_evaluation
end
end LongRunVariance.Symbol.Propagation

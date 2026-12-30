import LongRunVariance.Normal

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory Finset
open scoped NNReal
variable {m : ℕ}

lemma free_entry (ls : Fin m → Layer) :
    HasSum (propagate (pointMass 0) (List.ofFn ls)) (∑' v, walk ls v) := by
  let endAt (v : Fin m → ℤ) := ∑ i, v i
  have g := (walk_sum ls).hasSum.tsum_fiberwise endAt
  have e (j : ℤ) : (∑' v : endAt ⁻¹' {j}, walk ls v.val) =
      propagate (pointMass 0) (List.ofFn ls) j := by
    rw [propagate_eq,tsum_subtype (endAt ⁻¹' {j}) (walk ls)]
    exact tsum_congr fun v => by simp [Set.indicator,toEnd,endAt]
  simp_rw [e] at g
  exact g

def freeSymbol (ls : Fin m → Layer) (ξ : Fin m → ℝ) :=
  ∏ i, ∑' k, (ls i).kernel k * phase (tilt ξ i*((k:ℝ)/2))

lemma free_sum (ls : Fin m → Layer) (ξ : Fin m → ℝ) :
    freeSymbol ls ξ = ∑' v, walk (fun i => bare (ls i)) v * phase (argument v ξ) := by
  have h := tensor_sum (fun i => (shift (ls i) (tilt ξ i)).kernel)
    (fun i => ∑' k, (shift (ls i) (tilt ξ i)).kernel k)
    (fun i => (shift (ls i) (tilt ξ i)).finite.hasSum)
  apply h.tsum_eq.symm.trans
  apply tsum_congr
  intro v
  simp only [walk,shift,bare,mul_one,prod_mul_distrib,phase_product]

theorem free_average (ls : Fin m → Layer) (q : Fin m → ℝ≥0)
    (diag : ∀ i j, (ls i).diagonal j = (exp (-(q i:ℝ)*((j:ℝ)/2)^2/2):ℂ)) :
    (∫ ξ, freeSymbol ls ξ ∂normals q) = ∑' j, propagate (pointMass 0) (List.ofFn ls) j := by
  let w := walk (fun i => bare (ls i))
  let f (v : Fin m → ℤ) (ξ : Fin m → ℝ) := w v * phase (argument v ξ)
  have he (v ξ) : ‖f v ξ‖ = ‖w v‖ := by simp [f,norm_mul,phase_norm]
  have hi (v) : Integrable (f v) (normals q) := by
    refine (integrable_const (‖w v‖)).mono' ?_ (ae_of_all _ fun ξ => (he v ξ).le)
    apply Continuous.aestronglyMeasurable
    unfold f phase argument
    fun_prop
  have hs : Summable (fun v => ∫ ξ, ‖f v ξ‖ ∂normals q) := by
    simp_rw [he,integral_const,probReal_univ,one_smul]
    exact (walk_sum _).norm
  simp_rw [free_sum]
  rw [← integral_tsum_of_summable_integral_norm hi hs,(free_entry ls).tsum_eq]
  apply tsum_congr
  intro v
  unfold f w
  rw [integral_const_mul,normal_product]
  simp only [walk,bare,mul_one,prod_mul_distrib,diag]

#print axioms free_average
end
end LongRunVariance.Symbol.Propagation

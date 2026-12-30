import Extraction.ProjectionStep

noncomputable section
namespace Extraction
open MeasureTheory Matrix Finset Equiv
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {K : X → X → ℝ} {N n : ℕ}

lemma ProjectionLaw.insert (h : ProjectionLaw μ K N) (x : Fin n → X)
    (i : Fin (n+1)) (σ : Perm (Fin n)) :
    Integrable (insertTerm K x i σ) μ ∧
    (∫ y, insertTerm K x i σ y ∂μ) = (if i = 0 then (N:ℝ) else -1) * term K x σ := by
  induction i using Fin.cases with
  | zero =>
    have e : insertTerm K x 0 σ = fun y => K y y * term K x σ := funext (head_term K x σ)
    rw [e,integral_mul_const,h.trace,if_pos rfl]
    exact ⟨h.diag.mul_const _,rfl⟩
  | succ i =>
    obtain ⟨j,rfl⟩ := σ.surjective i
    rw [funext (split_term K x σ j),if_neg (Fin.succ_ne_zero _)]
    refine ⟨(h.pair _ _).mul_const _,?_⟩
    rw [integral_mul_const,h.reproduce,term,← mul_prod_erase _ _ (mem_univ j)]
    ring

/-- Integrating one point out of a projection determinant multiplies
the smaller determinant by N−n. No invertibility of a sample is needed. -/
theorem ProjectionLaw.contract (h : ProjectionLaw μ K N) (x : Fin n → X) :
    (∫ y, minor K (Fin.cons y x) ∂μ) = ((N:ℝ)-n) * minor K x := by
  simp_rw [expand_minor]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun σ _ => (h.insert x i σ).1))]
  have e (i : Fin (n+1)) : (∫ y, ∑ σ, insertTerm K x i σ y ∂μ) =
      (if i = 0 then (N:ℝ) else -1) * minor K x := by
    rw [integral_finsetSum _ (fun σ _ => (h.insert x i σ).1),minor,det_apply',mul_sum]
    exact sum_congr rfl fun σ _ => (h.insert x i σ).2
  simp_rw [e]
  rw [Fin.sum_univ_succ]
  simp
  <;> ring

#print axioms ProjectionLaw.contract
end Extraction

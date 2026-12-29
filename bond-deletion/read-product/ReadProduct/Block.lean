import ReadProduct.Bits
import ReadProduct.Extremes
import ReadProduct.Support

/-!
# One associated block with frozen nonreaders

Apply the piecewise bit test to the positive support. Only indices in `s`
are charged. The others have the same value before and after averaging.
-/

namespace ReadProduct
open Finset

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Preorder Ω]
  {p : Ω → ℝ} {w : ι → ℝ} {f : Finset ι → ℝ} {X : Ω → ι → ℝ}

/-- The single-block inequality in a form that can be iterated. -/
theorem block_average (hp : ∀ t, 0 ≤ p t) (hprob : ∑ t, p t = 1)
    (hassoc : ∀ u v : Ω → ℝ, Monotone u → Monotone v →
      (∑ t, p t * u t) * (∑ t, p t * v t) ≤ ∑ t, p t * (u t * v t))
    (hf : Monotone f) (hw : ∀ i, 0 < w i)
    {s : Finset ι} (hs : ∑ i ∈ s, w i ≤ 1)
    (hX : Monotone X) (hmem : ∀ t, X t ∈ Set.Icc 0 1)
    {c : ι → ℝ} (hc : c ∈ Set.Icc 0 1) (hfix : ∀ t i, i ∉ s → X t i = c i) :
    (∑ t, p t * bitExtension f w (X t)) ≤ bitExtension f w (fun i => ∑ t, p t * X t i) := by
  have he (t : Ω) : s.piecewise (X t) c = X t := by
    funext i
    by_cases hi : i ∈ s
    · exact piecewise_eq_of_mem _ _ _ hi
    · exact (piecewise_eq_of_notMem _ _ _ hi).trans (hfix t i hi).symm
  have he' : s.piecewise (fun i => ∑ t, p t * X t i) c = (fun i => ∑ t, p t * X t i) := by
    funext i
    by_cases hi : i ∈ s
    · exact piecewise_eq_of_mem _ _ _ hi
    · rw [piecewise_eq_of_notMem _ _ _ hi]
      simp only [fun t => hfix t i hi, ← sum_mul, hprob, one_mul]
  -- Use the active-set specialization of the two analytic modules.
  have h := associated_jensen (p := fun t : {t // 0 < p t} => p t.val)
    (fun t => t.property) (support_total hp hprob) (support_association hp hprob hassoc)
    (continuousOn_bitExtension_piecewise s f hw c)
    (faceTest_bitExtension_piecewise hf hw hs hc)
    (X := fun t => X t.val) (fun _ _ h => hX h) (fun t => hmem t.val)
  simp only [he, sum_support hp (fun t => bitExtension f w (X t)),
    fun i => sum_support hp (fun t => X t i), he'] at h
  exact h

end ReadProduct

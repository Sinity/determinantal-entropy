import Extraction.Interval
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace Extraction
open MeasureTheory Matrix Set
variable {X L H : Type} [MeasurableSpace L] [MeasurableSpace H]
  {ν : Measure L} {τ : Measure H} [SigmaFinite ν] [SigmaFinite τ]

/-- Integrate each term of the factorized polynomial on its own two domains. -/
theorem separated_integral {n : ℕ} (a : X → Fin n → L → ℝ) (b : X → Fin n → H → ℝ)
    (D : X → X → L × H → ℝ)
    (integrable : ∀ x y k, Integrable (fun z : L × H => a x k z.1 * b y k z.2) (ν.prod τ))
    (expand : ∀ x y z, D x y z = ∑ k, a x k z.1 * b y k z.2) :
    Separated (fun x y => ∫ z, D x y z ∂ν.prod τ) n := by
  refine ⟨fun x k => ∫ l, a x k l ∂ν, fun y k => ∫ u, b y k u ∂τ,?_⟩
  intro x y
  simp_rw [expand]
  rw [integral_finsetSum _ (fun k _ => integrable x y k)]
  exact Finset.sum_congr rfl fun k _ => integral_prod_mul (a x k) (b y k)

variable {F J : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] [NeZero μ]
    [Field F] [Fintype J] [DecidableEq J] [LinearOrder X] [Nonempty X] [NoMaxOrder X]
    [TopologicalSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X] [Measure.IsOpenPosMeasure μ]
    [OrderClosedTopology X] {ι : ℝ →+* F} {P : X → X → ℝ}
    {A : Matrix J J F} {R : J → X → F} {C : X → J → F} {K : X → X → F}

/-- D includes the lower-tail cutoff at x and upper-tail cutoff at y.
The reversed cutoffs remove a positive-measure patch when y < x. -/
theorem Pinned.no_integrated_tail (h : Pinned ι μ P A R C K)
    {n : ℕ} (a : X → Fin n → L → ℝ) (b : X → Fin n → H → ℝ) (D : X → X → L × H → ℝ)
    (integrable : ∀ x y k, Integrable (fun z : L × H => a x k z.1 * b y k z.2) (ν.prod τ))
    (expand : ∀ x y z, D x y z = ∑ k, a x k z.1 * b y k z.2)
    (density : ∀ x y, x < y → P x y = ∫ z, D x y z ∂ν.prod τ)
    (symm : ∀ x y, P x y = P y x)
    (mono : ∀ x y, y < x → ∀ z, D y x z ≤ D x y z)
    (patch : ∀ x y, y < x → 0 < (ν.prod τ) {z | D y x z < D x y z}) : False := by
  apply h.no_extension (separated_integral a b D integrable expand)
  · exact fun x y hxy => (density x y hxy).symm
  intro x y hy
  rw [symm x y,density y x hy]
  have hi (s t : X) : Integrable (D s t) (ν.prod τ) := by
    rw [show D s t = (fun z => ∑ k, a s k z.1 * b t k z.2) from funext (expand s t)]
    exact integrable_finsetSum _ fun k _ => integrable s t k
  have g : 0 ≤ D x y - D y x := sub_nonneg.mpr (mono x y hy)
  have p := (integral_pos_iff_support_of_nonneg g ((hi x y).sub (hi y x))).mpr
    ((patch x y hy).trans_le (measure_mono (show {z | D y x z < D x y z} ⊆
      Function.support (D x y - D y x) from fun z hz => sub_ne_zero.mpr (ne_of_gt hz))))
  simp only [Pi.sub_apply] at p
  rw [integral_sub (hi x y) (hi y x)] at p
  exact (sub_pos.mp p).ne'

#print axioms Pinned.no_integrated_tail
end Extraction

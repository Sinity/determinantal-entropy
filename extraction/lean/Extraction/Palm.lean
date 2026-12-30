import Extraction.Fubini

/-! Eliminate any number of fixed anchors, including the empty family.
We only need the correlations on an interval where the two remaining
locations are permitted. The joint determinants include all anchors. -/
noncomputable section
namespace Extraction
open MeasureTheory Matrix Filter Topology
variable {X F J : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] [NeZero μ]
    [Field F] [Fintype J] [DecidableEq J]

def anchored (A : Matrix J J F) (R : J → X → F) (C : X → J → F)
    (K : X → X → F) {I : Type} [Fintype I] [DecidableEq I] (x : I → X) :=
  (Matrix.fromBlocks A (Matrix.of fun i j => R i (x j))
    (Matrix.of fun i j => C (x i) j) (Matrix.of fun i j => K (x i) (x j))).det

lemma eliminate (A : Matrix J J F) [Invertible A] (R : J → X → F) (C : X → J → F)
    (K : X → X → F) {I : Type} [Fintype I] [DecidableEq I] (x : I → X) :
    anchored A R C K x = A.det * minor (reduce A R C K) x := by
  unfold anchored minor
  rw [Matrix.det_fromBlocks₁₁]
  rfl

/-- The input density P is normalized by the anchor determinant. -/
structure Pinned (ι : ℝ →+* F) (μ : Measure X) (P : X → X → ℝ)
    (A : Matrix J J F) (R : J → X → F) (C : X → J → F) (K : X → X → F) : Prop where
  invertible : A.det ≠ 0
  one : ∀ᵐ x ∂μ, anchored A R C K ![x] ≠ 0
  two : ∀ᵐ z ∂Measure.pi (fun _ : Fin 2 => μ),
    A.det * ι (P (z 0) (z 1)) = anchored A R C K z ∧ P (z 0) (z 1) ≠ 0
  three : ∀ᵐ z ∂Measure.pi (fun _ : Unit ⊕ Fin 2 => μ), anchored A R C K z = 0
  four : ∀ᵐ z ∂Measure.pi (fun _ : Unit ⊕ Fin 3 => μ), anchored A R C K z = 0

def cross (P : X → X → ℝ) (m : ℕ) (y : Fin m ⊕ Fin m → X) :=
  Matrix.of fun i j => P (y (.inl i)) (y (.inr j))

variable {ι : ℝ →+* F} {P : X → X → ℝ}
    {A : Matrix J J F} {R : J → X → F} {C : X → J → F} {K : X → X → F}

theorem Pinned.samples (h : Pinned ι μ P A R C K) (m : ℕ) :
    ∀ᵐ y ∂Measure.pi (fun _ : Fin m ⊕ Fin m => μ), Sample ι (cross P m y) := by
  letI := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr h.invertible)
  apply finite_samples ι (reduce A R C K) P
  · filter_upwards [h.one] with x hx
    rw [eliminate] at hx
    simpa [minor,Matrix.det_unique] using right_ne_zero_of_mul hx
  · filter_upwards [h.two] with z hz
    obtain ⟨eq,hz⟩ := hz
    rw [eliminate,minor,Matrix.det_fin_two] at eq
    have e : ι (P (z 0) (z 1)) = pair (reduce A R C K) (z 0) (z 1) :=
      mul_left_cancel₀ h.invertible eq
    exact ⟨e, e ▸ (map_ne_zero_iff ι ι.injective).mpr hz⟩
  · filter_upwards [h.three] with z hz
    rw [eliminate] at hz
    exact (mul_eq_zero.mp hz).resolve_left h.invertible
  · filter_upwards [h.four] with z hz
    rw [eliminate] at hz
    exact (mul_eq_zero.mp hz).resolve_left h.invertible

#print axioms Pinned.samples

variable [TopologicalSpace X] [OpensMeasurableSpace X] [Measure.IsOpenPosMeasure μ]

/-- Every separated cross sample lies in the open region on which the density
is continuous. The limit need only hold along the displayed family. -/
theorem Pinned.no_gap (h : Pinned ι μ P A R C K)
    {U : Set (Fin 5 ⊕ Fin 5 → X)} (hu : IsOpen U) (hc : ContinuousOn (cross P 5) U)
    {α : Type} {l : Filter α} [l.NeBot] (y : α → Fin 5 ⊕ Fin 5 → X)
    (hy : ∀ᶠ u in l, y u ∈ U) (scale : α → ℝ)
    {t : Fin 5 → ℝ} (ht : Function.Injective t) (hp : ∀ i, 0 < t i)
    {r : ℕ} (hr : 1 ≤ r) {c : ℝ} (hn : c ≠ 0)
    (lim : ∀ i j, Tendsto (fun u => scale u * P (y u (.inl i)) (y u (.inr j))) l
      (𝓝 (c * (t i + (t j)⁻¹)^((r+2)*(r+1)+r)))) : False :=
  gap_excludes_kernel ht hp hr hn (cross P 5) hu hc y hy scale lim
    (ae_restrict_of_ae (h.samples 5))

/-- The extension is a sum of n products. It only has to agree on the
strictly upper triangle and differ at the diagonal of interlaced samples. -/
theorem Pinned.no_tail [SecondCountableTopology X] (h : Pinned ι μ P A R C K)
    {m n : ℕ} (hm : n+4 < m) {U : Set (Fin m ⊕ Fin m → X)}
    (hu : IsOpen U) (hne : U.Nonempty) (f g : X → Fin n → ℝ)
    (above : ∀ y ∈ U, ∀ i j, i < j →
      (∑ k, f (y (.inl i)) k * g (y (.inr j)) k) = P (y (.inl i)) (y (.inr j)))
    (below : ∀ y ∈ U, ∀ i,
      (∑ k, f (y (.inl i)) k * g (y (.inr i)) k) ≠ P (y (.inl i)) (y (.inr i))) : False :=
  tail_excludes_kernel hm (cross P m) hu hne (fun y i => f (y (.inl i)))
    (fun y j => g (y (.inr j))) above below (ae_restrict_of_ae (h.samples m))

#print axioms Pinned.no_gap
#print axioms Pinned.no_tail
end Extraction

import Extraction.TailPatch
import Extraction.TailTerms
import Extraction.Integrals

noncomputable section
namespace Extraction
open MeasureTheory Matrix Set
variable {X F I : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] [NeZero μ]
    [Field F] [Fintype I] [DecidableEq I] [LinearOrder X] [Nonempty X] [NoMaxOrder X]
    [TopologicalSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X]
    [Measure.IsOpenPosMeasure μ] [OrderClosedTopology X] {ι : ℝ →+* F} {P : X → X → ℝ}
    {A : Matrix I I F} {R : I → X → F} {C : X → I → F} {K : X → X → F}
    {k l u : ℕ}

/-- An omitted upper tail rules out a scalar kernel on the pinned window.
The lower tail may be empty, and there need not be any anchors. -/
theorem Pinned.no_block (h : Pinned ι μ P A R C K)
    {J : Set ℝ} [J.OrdConnected] (o : IsOpen J)
    (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t) (hp : ∀ t ∈ J, 0 < w t)
    {c : ℝ} (hc : 0 < c) {a : Tuple k} (ha : StrictMono a) (aJ : ∀ i, a i ∈ J)
    (v : X → ℝ) (hv : StrictMono v) (vJ : ∀ x, v x ∈ J) (b : ∀ x i, a i < v x)
    (l : ℕ) (hu : 0 < u)
    (moment : ∀ i ≤ 2*(tailSize k l u-1), Integrable (fun z : ℝ => z^i * w z))
    (symm : ∀ x y, P x y = P y x)
    (law : ∀ x y, x < y → P x y = ∫ z : Tuple l × Tuple u,
      tailModel w c a (v x) (v y) z ∂volume.prod volume) : False := by
  let e := (Fintype.equivFin (MonomialIndex (tailSize k l u))).symm
  refine h.no_integrated_tail (ν := volume) (τ := volume)
    (fun x i => lowTerm w c a (v x) (e i))
    (fun y i => highTerm w (v y) (e i))
    (fun x y (z : Tuple l × Tuple u) => tailModel w c a (v x) (v y) z)
    (fun x y i => terms_integrable w c a (v x) (v y) (e i) moment)
    ?_ law symm (fun x y hy => tail_mono w hw hc.le a (hv hy))
    (fun x y hy => tail_patch o w hp hc ha aJ (vJ x) (vJ y) (hv hy) (b y) hu l)
  intro x y z
  rw [tail_expansion]
  exact (e.sum_comp (fun s => lowTerm w c a (v x) s z.1 * highTerm w (v y) s z.2)).symm

#print axioms Pinned.no_block
end Extraction

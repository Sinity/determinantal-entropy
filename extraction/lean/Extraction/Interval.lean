import Extraction.Palm
import Mathlib.Topology.Order.OrderClosed

noncomputable section
namespace Extraction
open MeasureTheory Matrix Set
variable {X F J : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] [NeZero μ]
    [Field F] [Fintype J] [DecidableEq J] [LinearOrder X] [Nonempty X] [NoMaxOrder X]
    [TopologicalSpace X] [OpensMeasurableSpace X] [Measure.IsOpenPosMeasure μ]
    [OrderClosedTopology X]

theorem interlace (m : ℕ) :
    ∃ U : Set (Fin m ⊕ Fin m → X), IsOpen U ∧ U.Nonempty ∧
      ∀ y ∈ U, (∀ i j, i < j → y (.inl i) < y (.inr j)) ∧
        ∀ i, y (.inr i) < y (.inl i) := by
  let V (i j : Fin m) : Set (Fin m ⊕ Fin m → X) :=
    {y | i < j → y (.inl i) < y (.inr j)}
  let W (i : Fin m) : Set (Fin m ⊕ Fin m → X) :=
    {y | y (.inr i) < y (.inl i)}
  have v (i j : Fin m) : IsOpen (V i j) := by
    by_cases h : i < j
    · simp only [V,h,true_implies]
      exact isOpen_lt (continuous_apply _) (continuous_apply _)
    · simp [V,h]
  have w (i : Fin m) : IsOpen (W i) := isOpen_lt (continuous_apply _) (continuous_apply _)
  refine ⟨(⋂ i, ⋂ j, V i j) ∩ ⋂ i, W i,
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (v i)).inter
      (isOpen_iInter_of_finite w),?_,?_⟩
  · obtain ⟨a,ha,_⟩ := Nat.exists_strictMono' (Classical.arbitrary X)
    refine ⟨Sum.elim (fun i => a (2*i.val+1)) (fun j => a (2*j.val)),?_⟩
    simp only [mem_inter_iff,mem_iInter,V,W,mem_setOf_eq,Sum.elim_inl,Sum.elim_inr]
    exact ⟨fun i j h => ha (by omega),fun i => ha (by omega)⟩
  · intro y hy
    simpa only [mem_inter_iff,mem_iInter,V,W,mem_setOf_eq] using hy

variable {ι : ℝ →+* F} {P E : X → X → ℝ}
    {A : Matrix J J F} {R : J → X → F} {C : X → J → F} {K : X → X → F}

theorem Pinned.no_extension [SecondCountableTopology X] (h : Pinned ι μ P A R C K)
    {n : ℕ} (e : Separated E n)
    (above : ∀ x y, x < y → E x y = P x y)
    (below : ∀ x y, y < x → E x y ≠ P x y) : False := by
  obtain ⟨U,hu,hne,hU⟩ := interlace (X := X) (n+5)
  obtain ⟨f,g,fg⟩ := e
  apply h.no_tail (by omega : n+4 < n+5) hu hne f g
  · intro y hy i j hij
    rw [← fg]
    exact above _ _ ((hU y hy).1 i j hij)
  · intro y hy i
    rw [← fg]
    exact below _ _ ((hU y hy).2 i)

#print axioms Pinned.no_extension
end Extraction

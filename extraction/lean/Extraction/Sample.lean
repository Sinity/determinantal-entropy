import Extraction.Minor
import Extraction.Tail
import Extraction.Gap
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
namespace Extraction
open MeasureTheory Matrix Filter Topology
variable {F : Type} [Field F] {m : ℕ}

/-- A different kernel and pivot may be chosen at each sample. The data used
here are the principal minors after eliminating the pinned anchors. -/
def Sample (ι : ℝ →+* F) (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ (A : Matrix Unit Unit F) (R : Unit → (Fin m ⊕ Fin m) → F)
      (C : (Fin m ⊕ Fin m) → Unit → F) (K : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → F),
    A.det ≠ 0 ∧ (∀ i, joint A R C K ![i] ≠ 0) ∧
    (∀ i j, joint A R C K ![i,j] = 0) ∧
    (∀ i j k, joint A R C K ![i,j,k] = 0) ∧
    ∀ i j, ι (M i j) = pair K (.inl i) (.inr j)

lemma sample_det {ι : ℝ →+* F} {M : Matrix (Fin m) (Fin m) ℝ}
    (hm : 4 < m) (h : Sample ι M) : M.det = 0 := by
  obtain ⟨A,R,C,K,ha,h2,h3,h4,e⟩ := h
  have H := rank_obstruction A ha R C K (.inl ⟨0,by omega⟩) h2 h3 h4
  apply ι.injective
  rw [map_zero,RingHom.map_det]
  have E : ι.mapMatrix M = Matrix.of fun i j => pair K (.inl i) (.inr j) := by
    ext i j
    exact e i j
  rw [E]
  exact obstruction H hm Sum.inl Sum.inr

lemma sample_tail {ι : ℝ →+* F} {M : Matrix (Fin m) (Fin m) ℝ}
    {n : ℕ} (hm : n+4 < m) (h : Sample ι M)
    (L R' : Fin m → Fin n → ℝ)
    (above : ∀ i j, i < j → (∑ k, L i k * R' j k) = M i j)
    (below : ∀ i, (∑ k, L i k * R' i k) ≠ M i i) : False := by
  obtain ⟨A,R,C,K,ha,h2,h3,h4,e⟩ := h
  have H := rank_obstruction A ha R C K (.inl ⟨0,by omega⟩) h2 h3 h4
  let f : Fin m ⊕ Fin m → Fin n → F := Sum.elim (fun i k => ι (L i k)) (fun _ _ => 0)
  let g : Fin m ⊕ Fin m → Fin n → F := Sum.elim (fun _ _ => 0) (fun j k => ι (R' j k))
  let E := fun i j => ∑ k, f i k * g j k
  have he : Separated E n := ⟨f,g,fun _ _ => rfl⟩
  let D := Matrix.of fun i j : Fin m => E (.inl i) (.inr j) - pair K (.inl i) (.inr j)
  have hz : D.det = 0 := obstruction (difference he H) hm Sum.inl Sum.inr
  have de (i j : Fin m) : D i j = ι ((∑ k, L i k * R' j k) - M i j) := by
    simp [D,E,f,g,map_sum,e]
  have tr : D.IsLowerTriangular := by
    intro i j hij
    rw [de,above i j hij,sub_self,map_zero]
  rw [Matrix.det_of_isLowerTriangular D tr] at hz
  apply (Finset.prod_ne_zero_iff.mpr _) hz
  intro i _
  rw [de]
  exact (map_ne_zero_iff ι ι.injective).mpr (sub_ne_zero.mpr (below i))

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
  [Measure.IsOpenPosMeasure μ] {U : Set X}

/-- Upgrade the a.e. finite test on an open sample domain using continuity
only of the observed density. No regularity is imposed on the kernel. -/
theorem everywhere {ι : ℝ →+* F} (hm : 4 < m)
    (M : X → Matrix (Fin m) (Fin m) ℝ) (hu : IsOpen U) (hc : ContinuousOn M U)
    (h : ∀ᵐ x ∂μ.restrict U, Sample ι (M x)) :
    ∀ x ∈ U, (M x).det = 0 := by
  have c : Continuous (fun B : Matrix (Fin m) (Fin m) ℝ => B.det) :=
    continuous_id.matrix_det
  exact fun _ hx => Measure.eqOn_open_of_ae_eq
    (h.mono fun _ hx => sample_det hm hx) hu (c.comp_continuousOn hc) continuousOn_const hx

#print axioms sample_tail
#print axioms everywhere

/-- The order-statistic density need only have the specified collision
limit along one family of disjoint samples. -/
theorem gap_excludes_kernel {ι : ℝ →+* F} {α : Type} {l : Filter α} [l.NeBot]
    {t : Fin 5 → ℝ} (ht : Function.Injective t) (hp : ∀ i, 0 < t i)
    {r : ℕ} (hr : 1 ≤ r) {C : ℝ} (hc : C ≠ 0)
    (M : X → Matrix (Fin 5) (Fin 5) ℝ) (hu : IsOpen U) (hM : ContinuousOn M U)
    (samples : α → X) (inside : ∀ᶠ u in l, samples u ∈ U) (scale : α → ℝ)
    (lim : ∀ i j, Tendsto (fun u => scale u * M (samples u) i j) l
      (𝓝 (C * (t i + (t j)⁻¹)^((r+2)*(r+1)+r)))) :
    ¬ (∀ᵐ x ∂μ.restrict U, Sample ι (M x)) := by
  intro h
  have H := everywhere (by decide : 4 < 5) M hu hM h
  have hs : 4 ≤ (r+2)*(r+1)+r :=
    le_trans (by decide : 4 ≤ 3*2+1)
      (Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) hr)
  have nonzero := missed_rank ht hp hs hc (fun u => scale u • M (samples u)) lim
  obtain ⟨u,h1,h2⟩ := (inside.and nonzero).exists
  apply h2
  rw [Matrix.det_smul,H _ h1,mul_zero]

theorem tail_excludes_kernel [OpensMeasurableSpace X] {ι : ℝ →+* F} {n : ℕ} (hm : n+4 < m)
    (M : X → Matrix (Fin m) (Fin m) ℝ) (hu : IsOpen U) (hne : U.Nonempty)
    (L R : X → Fin m → Fin n → ℝ)
    (above : ∀ x ∈ U, ∀ i j, i < j → (∑ k, L x i k * R x j k) = M x i j)
    (below : ∀ x ∈ U, ∀ i, (∑ k, L x i k * R x i k) ≠ M x i i) :
    ¬ (∀ᵐ x ∂μ.restrict U, Sample ι (M x)) := by
  intro h
  have nh : μ U ≠ 0 := hu.measure_ne_zero μ hne
  haveI : NeZero (μ.restrict U) := ⟨mt Measure.restrict_eq_zero.mp nh⟩
  obtain ⟨x,hx,hk⟩ := ((ae_restrict_mem hu.measurableSet).and h).exists
  exact sample_tail hm hk (L x) (R x) (above x hx) (below x hx)

#print axioms gap_excludes_kernel
#print axioms tail_excludes_kernel
end Extraction

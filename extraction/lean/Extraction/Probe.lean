import Extraction.GapContinuous
import Extraction.Window

noncomputable section
namespace Extraction
open MeasureTheory Set Matrix Filter Topology
open scoped Classical
variable {S : Set ℝ}

def probe (a : S) (t ε : ℝ) : S :=
  if h : a.val + ε*t ∈ S then ⟨_,h⟩ else a

lemma probe_eq (o : IsOpen S) (a : S) (t : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (probe a t ε).val = a.val + ε*t := by
  have g : Tendsto (fun ε : ℝ => a.val + ε*t) (𝓝[>] 0) (𝓝 a.val) := by
    simpa using (tendsto_const_nhds (x := a.val) (f := 𝓝[>] (0 : ℝ))).add
      ((show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const t)
  filter_upwards [g.eventually (o.mem_nhds a.property)] with ε h
  change a.val + ε*t ∈ S at h
  rw [probe,dif_pos h]

lemma probe_tendsto (o : IsOpen S) (a : S) (t : ℝ) :
    Tendsto (probe a t) (𝓝[>] 0) (𝓝 a) := by
  apply tendsto_subtype_rng.mpr
  have g : Tendsto (fun ε : ℝ => a.val + ε*t) (𝓝[>] 0) (𝓝 a.val) := by
    simpa using (tendsto_const_nhds (x := a.val) (f := 𝓝[>] (0 : ℝ))).add
      ((show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const t)
  exact g.congr' ((probe_eq o a t).mono fun _ e => e.symm)

def rectangle (S : Set ℝ) :=
  {z : Fin 5 ⊕ Fin 5 → S | ∀ i j, z (.inl i) < z (.inr j)}

lemma rectangle_open (S : Set ℝ) : IsOpen (rectangle S) := by
  rw [show rectangle S = ⋂ i, ⋂ j, {z : Fin 5 ⊕ Fin 5 → S | z (.inl i) < z (.inr j)} by
    ext; simp [rectangle]]
  exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (continuous_apply _) (continuous_apply _)

lemma rectangle_continuous {P G : S → S → ℝ} (s : ℕ) (g : Continuous (Function.uncurry G))
    (law : ∀ x y : S, x < y → P x y = (y.val-x.val)^s * G x y) :
    ContinuousOn (cross P 5) (rectangle S) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro i j
  let x (z : rectangle S) := z.val (.inl i)
  let y (z : rectangle S) := z.val (.inr j)
  have cx : Continuous x := (continuous_apply _).comp continuous_subtype_val
  have cy : Continuous y := (continuous_apply _).comp continuous_subtype_val
  exact (((cy.subtype_val.sub cx.subtype_val).pow s).mul (g.comp (cx.prodMk cy))).congr
    fun z => (law _ _ (z.property i j)).symm

#print axioms probe_tendsto
#print axioms rectangle_continuous
end Extraction

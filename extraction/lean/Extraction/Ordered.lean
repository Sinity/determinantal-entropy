import Extraction.Envelope

noncomputable section
namespace Extraction
open MeasureTheory Matrix Finset Filter Topology
open scoped Classical
variable {T : Type} [TopologicalSpace T] {n : ℕ}

def ordered (w : ℝ → ℝ) (v : Fin n → ℝ) : ℝ :=
  if StrictMono v then density w v else 0

/-- At the boundary of the ordered region the determinant vanishes.
The weight need only be continuous along the moving coordinates. -/
theorem ordered_at (w : ℝ → ℝ) (v : T → Fin n → ℝ) (t : T)
    (hv : ∀ i, ContinuousAt (fun u => v u i) t)
    (hw : ∀ i, ContinuousAt (fun u => w (v u i)) t) :
    ContinuousAt (fun u => ordered w (v u)) t := by
  have hd : ContinuousAt (fun u => density w (v u)) t := by
    simp only [density,det_vandermonde]
    have d : ContinuousAt (fun u => ∏ i, ∏ j ∈ Ioi i, (v u j - v u i)) t := by
      exact tendsto_finsetProd univ fun i _ =>
        tendsto_finsetProd (Ioi i) fun j _ => (hv j).sub (hv i)
    have p : ContinuousAt (fun u => ∏ i, w (v u i)) t :=
      tendsto_finsetProd univ fun i _ => hw i
    exact (d.pow 2).mul p
  change Tendsto _ (𝓝 t) (𝓝 (ordered w (v t)))
  by_cases inc : StrictMono (v t)
  · have g : ∀ᶠ u in 𝓝 t, ∀ i j, i < j → v u i < v u j := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases h : i < j
      · exact ((hv i).eventually_lt (hv j) (inc h)).mono fun u hu _ => hu
      · exact Eventually.of_forall fun _ h' => (h h').elim
    rw [show ordered w (v t) = density w (v t) from if_pos inc]
    exact hd.tendsto.congr' (g.mono fun u hu => (if_pos (show StrictMono (v u) from
      fun i j h => hu i j h)).symm)
  rw [show ordered w (v t) = 0 from if_neg inc]
  by_cases inj : Function.Injective (v t)
  · have fail : ∃ i j, i < j ∧ v t j < v t i := by
      by_contra! h
      exact inc fun i j ij => lt_of_le_of_ne (h i j ij) (inj.ne ij.ne)
    obtain ⟨i,j,h,g⟩ := fail
    apply tendsto_const_nhds.congr'
    filter_upwards [(hv j).eventually_lt (hv i) g] with u hu
    exact (if_neg (show ¬StrictMono (v u) from fun e => (e h).not_gt hu)).symm
  have zero : density w (v t) = 0 := by
    rw [density,det_vandermonde_eq_zero_iff.mpr (by
      unfold Function.Injective at inj
      push Not at inj
      obtain ⟨i,j,h,g⟩ := inj
      exact ⟨i,j,h,g⟩)]
    ring
  have q := hd.tendsto
  rw [zero] at q
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_zero_iff_norm_tendsto_zero.mp q)
  intro u
  unfold ordered
  split <;> simp

#print axioms ordered_at
end Extraction

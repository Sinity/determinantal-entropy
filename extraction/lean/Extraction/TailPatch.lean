import Extraction.Pack
import Extraction.TailDistinct

noncomputable section
namespace Extraction
open Set MeasureTheory Matrix
variable {k l u : ℕ}

theorem tail_patch {J : Set ℝ} [jo : J.OrdConnected] (o : IsOpen J)
    (w : ℝ → ℝ) (hw : ∀ t ∈ J, 0 < w t) {c : ℝ} (hc : 0 < c)
    {a : Tuple k} (ha : StrictMono a) (aJ : ∀ i, a i ∈ J)
    {x y : ℝ} (xJ : x ∈ J) (yJ : y ∈ J) (hy : y < x) (b : ∀ i, a i < y)
    (hu : 0 < u) (l : ℕ) :
    0 < (volume.prod volume) {z : Tuple l × Tuple u | tailModel w c a y x z < tailModel w c a x y z} := by
  let L := pack l (belowAnchors J a y)
  let H := pack u (Ioo y x)
  have p := (pack_open l (below_open o a y)).prod (pack_open u (isOpen_Ioo (a := y) (b := x)))
  have g : (L ×ˢ H).Nonempty := (pack_nonempty l (below_open o a y)
    (below_nonempty o aJ yJ)).prod (pack_nonempty u isOpen_Ioo (Set.nonempty_Ioo.mpr hy))
  apply lt_of_lt_of_le (p.measure_pos (volume.prod volume) g)
  apply measure_mono
  intro z hz
  change z.1 ∈ L ∧ z.2 ∈ H at hz
  have d : z.1 ∈ lowerSet l a y := ⟨hz.1.1,fun i => (hz.1.2 i).1.2,
    fun i j => mem_iInter.mp (hz.1.2 i).2 j⟩
  have e : z.2 ∈ upperSet u y := ⟨hz.2.1,fun i => (hz.2.2 i).1⟩
  have f (i) : z.2 i < x := (hz.2.2 i).2
  have lo : z.1 ∈ lowerSet l a x := ⟨d.1,fun i => (d.2.1 i).trans hy,d.2.2⟩
  have bad : z.2 ∉ upperSet u x := fun h => (h.2 ⟨0,hu⟩).not_ge (f _).le
  have inj := tail_inj hy ha b d e f
  have mem : ∀ i, tailTuple a x y z i ∈ J :=
    cons_all (P := fun t => t ∈ J) xJ (cons_all (P := fun t => t ∈ J) yJ
      (append_all (P := fun t => t ∈ J) aJ (append_all (P := fun t => t ∈ J)
        (fun i => (hz.1.2 i).1.1) (fun i => jo.out yJ xJ ⟨(e.2 i).le,(f i).le⟩))))
  simp only [mem_setOf_eq,tailModel,bad,and_false,if_false,lo,e,and_self,if_true]
  exact mul_pos hc (mul_pos (sq_pos_of_ne_zero (det_vandermonde_ne_zero_iff.mpr inj))
    (Finset.prod_pos fun i _ => hw _ (mem i)))

#print axioms tail_patch
end Extraction

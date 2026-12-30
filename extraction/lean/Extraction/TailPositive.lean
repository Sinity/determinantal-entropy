import Extraction.TailPatch
import Extraction.TailTerms

noncomputable section
namespace Extraction
open MeasureTheory Set Matrix
variable {k l u : ℕ}

lemma tail_integrable (w : ℝ → ℝ) (c : ℝ) (a : Tuple k) (x y : ℝ)
    (moment : ∀ i ≤ 2*(tailSize k l u-1), Integrable (fun z : ℝ => z^i * w z)) :
    Integrable (tailModel (l := l) (u := u) w c a x y) (volume.prod volume) := by
  rw [funext (tail_expansion (l := l) (u := u) w c a x y)]
  exact integrable_finsetSum _ fun s _ => terms_integrable w c a x y s moment

lemma genuine_inj {a : Tuple k} {z : Tuple l × Tuple u} {x y : ℝ}
    (hy : x < y) (ha : StrictMono a) (b : ∀ i, a i < x)
    (lo : z.1 ∈ lowerSet l a x) (hi : z.2 ∈ upperSet u y) :
    Function.Injective (tailTuple a x y z) := by
  have d (t : ℝ) (h : x ≤ t) (g : t ≤ y) (i : Fin (k+(l+u))) :
      Fin.append a (Fin.append z.1 z.2) i ≠ t :=
    append_all (P := fun r => r ≠ t) (fun j => ((b j).trans_le h).ne)
      (append_all (P := fun r => r ≠ t) (fun j => ((lo.2.1 j).trans_le h).ne)
        (fun j => (g.trans_lt (hi.2 j)).ne')) i
  refine Fin.cons_injective_iff.mpr ⟨?_,Fin.cons_injective_iff.mpr ⟨?_,?_⟩⟩
  · rintro ⟨i,g⟩
    exact cons_all (P := fun t => t ≠ x) hy.ne' (d x le_rfl hy.le) i g
  · rintro ⟨i,g⟩
    exact d y hy.le le_rfl i g
  · refine Fin.append_injective_iff.mpr ⟨ha.injective, Fin.append_injective_iff.mpr
      ⟨lo.1.injective,hi.1.injective,fun i j => (((lo.2.1 i).trans hy).trans (hi.2 j)).ne⟩,?_⟩
    exact fun i => append_all (P := fun t => a i ≠ t)
      (fun j => (lo.2.2 j i).ne') (fun j => (((b i).trans hy).trans (hi.2 j)).ne)

theorem tail_positive {J : Set ℝ} (o : IsOpen J)
    (w : ℝ → ℝ) (hn : ∀ t, 0 ≤ w t) (hw : ∀ t ∈ J, 0 < w t) {c : ℝ} (hc : 0 < c)
    {a : Tuple k} (ha : StrictMono a) (aJ : ∀ i, a i ∈ J)
    {x y : ℝ} (xJ : x ∈ J) (yJ : y ∈ J) (hy : x < y) (b : ∀ i, a i < x)
    (moment : ∀ i ≤ 2*(tailSize k l u-1), Integrable (fun z : ℝ => z^i * w z)) :
    0 < ∫ z : Tuple l × Tuple u, tailModel w c a x y z ∂volume.prod volume := by
  have nn : 0 ≤ tailModel (l := l) (u := u) w c a x y := by
    intro z
    change 0 ≤ tailModel w c a x y z
    unfold tailModel
    split
    · exact mul_nonneg hc.le (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => hn _))
    · exact le_rfl
  rw [integral_pos_iff_support_of_nonneg nn (tail_integrable w c a x y moment)]
  letI := open_no_max o
  obtain ⟨r,hr⟩ := exists_gt (⟨y,yJ⟩ : J)
  have g : (J ∩ Ioi y).Nonempty := ⟨r,r.property,hr⟩
  have p := (pack_open l (below_open o a x)).prod (pack_open u (o.inter (isOpen_Ioi (a := y))))
  apply lt_of_lt_of_le (p.measure_pos (volume.prod volume)
    ((pack_nonempty l (below_open o a x) (below_nonempty o aJ xJ)).prod
      (pack_nonempty u (o.inter isOpen_Ioi) g)))
  apply measure_mono
  intro z hz
  have d : z.1 ∈ lowerSet l a x := ⟨hz.1.1,fun i => (hz.1.2 i).1.2,
    fun i j => mem_iInter.mp (hz.1.2 i).2 j⟩
  have e : z.2 ∈ upperSet u y := ⟨hz.2.1,fun i => (hz.2.2 i).2⟩
  have inj := genuine_inj hy ha b d e
  have mem : ∀ i, tailTuple a x y z i ∈ J :=
    cons_all (P := fun t => t ∈ J) xJ (cons_all (P := fun t => t ∈ J) yJ
      (append_all (P := fun t => t ∈ J) aJ (append_all (P := fun t => t ∈ J)
        (fun i => (hz.1.2 i).1.1) (fun i => (hz.2.2 i).1))))
  rw [Function.mem_support,tailModel,if_pos ⟨d,e⟩]
  exact (mul_pos hc (mul_pos (sq_pos_of_ne_zero (det_vandermonde_ne_zero_iff.mpr inj))
    (Finset.prod_pos fun i _ => hw _ (mem i)))).ne'

#print axioms tail_positive
end Extraction

import Extraction.Fill
import Extraction.Colors

noncomputable section
namespace Extraction
open MeasureTheory List Rank
variable {m p q : ℕ}

lemma label_counts (a : Tuple m) (L : List (Rank p q)) (lab : L.Perm (labels a p q)) :
    (L.map kept).count true = m ∧ (L.map kept).count false = p+q := by
  have g := lab.map kept
  rw [g.count_eq,g.count_eq]
  simp [labels,List.map_map,Function.comp_def,kept,ofFn_const,
    (count_other m).1,(count_other (p+q)).2]

lemma omitted_order (a : Tuple m) (L : List (Rank p q)) (lab : L.Perm (labels a p q)) :
    ∃ e : Fin ((L.map kept).count false) ≃ Fin p ⊕ Fin q, ofFn e = L.filterMap omittedAt := by
  have h := omitted_perm a L lab
  let v := L.filterMap omittedAt
  have g := (label_counts a L lab).2
  have len : v.length = (L.map kept).count false := by
    rw [g]
    simpa using h.length_eq
  let f (i : Fin ((L.map kept).count false)) := v.get (i.cast len.symm)
  have vf : ofFn f = v := by
    apply List.ext_getElem
    · simp [len]
    intro i hi hj
    simp [f]
  have onto : Function.Surjective f := by
    intro x
    change x ∈ Set.range f
    apply List.mem_ofFn.mp
    rw [vf]
    apply h.mem_iff.mpr
    cases x <;> simp
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto,by simp [g]⟩
  exact ⟨Equiv.ofBijective f bij,vf⟩

lemma hidden_change {n : ℕ} (e : Fin n ≃ Fin p ⊕ Fin q) (f : Tuple n → ℝ) :
    (∫ x, f x) = ∫ y : Tuple p × Tuple q, f (Sum.elim y.1 y.2 ∘ e) ∂volume.prod volume := by
  let g := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => ℝ)).symm
  let b := (MeasurableEquiv.piCongrLeft (fun _ : Fin p ⊕ Fin q => ℝ) e).symm
  have hg : MeasurePreserving g ((volume : Measure (Tuple p)).prod (volume : Measure (Tuple q))) volume :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ => volume)
  have hb : MeasurePreserving b volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).symm
  rw [← hb.integral_comp' f,← hg.integral_comp' (fun y => f (b y))]
  apply integral_congr_ae
  filter_upwards with y
  apply congrArg f
  funext i
  exact Equiv.piCongrLeft_symm_apply (fun _ => ℝ) e (g y) i

#print axioms hidden_change
#print axioms omitted_order
end Extraction

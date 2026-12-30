import Extraction.Mass

noncomputable section
namespace Extraction
open MeasureTheory List
variable {m : ℕ}

lemma permuted (f : Tuple m → ℝ) (hf : Measurable f) (hi : Integrable f)
    (σ : Equiv.Perm (Fin m)) :
    Measurable (fun x : Tuple m => f (x ∘ σ)) ∧ Integrable (fun x : Tuple m => f (x ∘ σ)) ∧
    (∫ x : Tuple m, f (x ∘ σ)) = ∫ x, f x := by
  let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ).symm
  have g : MeasurePreserving e volume volume := (volume_measurePreserving_piCongrLeft _ σ).symm
  have q (x : Tuple m) : x ∘ σ = e x := by
    funext i
    exact (Equiv.piCongrLeft_symm_apply (fun _ => ℝ) σ x i).symm
  simp_rw [q]
  exact ⟨hf.comp g.measurable,g.integrable_comp_of_integrable hi,g.integral_comp' f⟩

lemma marginal_symm (I : List Bool) (w : ℝ → ℝ) (a b : Tuple m)
    (h : (ofFn a).Perm (ofFn b)) : marginal I w a = marginal I w b := by
  have eq := (((_root_.Tuple.sort a).ofFn_comp_perm a).trans h).trans
    ((_root_.Tuple.sort b).ofFn_comp_perm b).symm
  unfold marginal
  rw [eq.eq_of_pairwise' (_root_.Tuple.monotone_sort a).sortedLE_ofFn.pairwise
    (_root_.Tuple.monotone_sort b).sortedLE_ofFn.pairwise]

lemma marginal_nonneg (I : List Bool) (w : ℝ → ℝ) (hn : ∀ t, 0 ≤ w t) (a : Tuple m) :
    0 ≤ marginal I w a := integral_nonneg fun _ => ordered_nonneg w hn _

theorem marginal_law (I : List Bool) (w : ℝ → ℝ) (hw : Measurable w)
    (moment : ∀ i ≤ 2*(I.length-1), Integrable (fun z : ℝ => z^i * w z)) :
    Measurable (marginal I w (m := I.count true)) ∧ Integrable (marginal I w (m := I.count true)) ∧
    (∫ x : Tuple (I.count true), marginal I w x) =
      ((I.count true).factorial : ℝ) * totalMass I.length w := by
  obtain ⟨hm,hi,g⟩ := raw_law I w hw moment
  have a := permuted _ hm hi
  rw [show (marginal I w (m := I.count true)) = _ from funext (fun x => marginal_sum I w x rfl)]
  refine ⟨Finset.measurable_fun_sum _ (fun σ _ => (a σ).1),
    integrable_finsetSum _ (fun σ _ => (a σ).2.1),?_⟩
  rw [integral_finsetSum _ (fun σ _ => (a σ).2.1)]
  simp_rw [fun σ => (a σ).2.2,g]
  simp [Fintype.card_perm]

#print axioms marginal_law
end Extraction

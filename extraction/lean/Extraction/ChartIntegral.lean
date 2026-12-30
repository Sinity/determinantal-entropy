import Extraction.Hidden

noncomputable section
namespace Extraction
open MeasureTheory List Rank Filter
variable {m p q : ℕ}

lemma measurable_ordered (w : ℝ → ℝ) (hw : Measurable w) (n : ℕ) :
    Measurable (ordered (n := n) w) := by
  have g : Measurable (density (n := n) w) := by
    unfold density
    simp_rw [Matrix.det_vandermonde]
    fun_prop
  exact Measurable.ite (tuple_order_open n).measurableSet g measurable_const

lemma chart_measurable (w : ℝ → ℝ) (hw : Measurable w) (L : List (Rank p q)) :
    Measurable (fun z : Tuple p × Tuple q => listOrdered w (L.map (value z.1 z.2))) := by
  have f (i : Fin L.length) :
      Measurable (fun z : Tuple p × Tuple q => value z.1 z.2 (L.get i)) := by
    generalize L.get i = j
    cases j
    · exact measurable_const
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd
  have e (z : Tuple p × Tuple q) :
      L.map (value z.1 z.2) = ofFn (fun i : Fin L.length => value z.1 z.2 (L.get i)) := by
    rw [← Function.comp_def,← List.map_ofFn,ofFn_get]
  simp_rw [e,ordered_list]
  exact (measurable_ordered w hw _).comp (measurable_pi_iff.mpr f)

lemma chart_bound (w : ℝ → ℝ) (a : Tuple m) (L : List (Rank p q)) (lab : L.Perm (labels a p q))
    (x : Tuple p) (y : Tuple q) :
    ‖listOrdered w (L.map (value x y))‖ ≤
      (∏ i, tailWeight (2*(m+(p+q)-1)) w (a i)) *
      ((∏ i, tailWeight (2*(m+(p+q)-1)) w (x i)) *
        ∏ i, tailWeight (2*(m+(p+q)-1)) w (y i)) := by
  have eq : density w (L.map (value x y)).get = density w (Fin.append a (Fin.append x y)) := by
    apply density_list
    rw [ofFn_get,ofFn_fin_append,ofFn_fin_append]
    simpa [labels,List.map_map,Function.comp_def,value] using lab.map (value x y)
  apply le_trans (b := ‖density w (L.map (value x y)).get‖)
  · unfold listOrdered ordered
    split <;> simp
  rw [eq]
  apply (density_bound w _).trans_eq
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,Fin.prod_univ_add,tailWeight]

lemma chart_integrable (w : ℝ → ℝ) (hw : Measurable w) (a : Tuple m)
    (L : List (Rank p q)) (lab : L.Perm (labels a p q))
    (moment : ∀ i ≤ 2*(m+(p+q)-1), Integrable (fun z : ℝ => z^i * w z)) :
    Integrable (fun z : Tuple p × Tuple q => listOrdered w (L.map (value z.1 z.2)))
      (volume.prod volume) := by
  let f := tailWeight (2*(m+(p+q)-1)) w
  have g (n : ℕ) : Integrable (fun z : Tuple n => ∏ i, f (z i)) :=
    Integrable.fintype_prod (μ := fun _ => volume) (f := fun _ => f) (fun _ => moment_weight w moment)
  exact (((g p).mul_prod (g q)).const_mul (∏ i, f (a i))).mono'
    (chart_measurable w hw L).aestronglyMeasurable
    (Eventually.of_forall fun z => chart_bound w a L lab z.1 z.2)

#print axioms chart_integrable
end Extraction

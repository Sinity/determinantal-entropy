import Extraction.Outside
import Extraction.Pack

noncomputable section
namespace Extraction
open MeasureTheory Matrix Finset Filter Topology
variable {m k n : ℕ}

def outerIntegral (d : ℕ) (w : ℝ → ℝ) (e : Equiv.Perm (Fin (k+n))) (x : Tuple k)
    (a : Tuple m) := ∫ z : Tuple n, outside d w a (place e x z)

lemma fits_open (d : ℕ) (a : Tuple m) (N : ℕ) : IsOpen {b : Tuple N | Fits d a b} := by
  let V (i : Fin m) (j : Fin N) :=
    {b : Tuple N | if j.val < d then b j < a i else a i < b j}
  have o (i j) : IsOpen (V i j) := by
    unfold V
    by_cases h : j.val < d
    · simp only [h,if_true]
      exact isOpen_lt (continuous_apply _) continuous_const
    simp only [h,if_false]
    exact isOpen_lt continuous_const (continuous_apply _)
  rw [show {b : Tuple N | Fits d a b} = {b : Tuple N | StrictMono b} ∩ ⋂ i, ⋂ j, V i j by
    ext; simp [Fits,V]]
  exact (tuple_order_open N).inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (o i))

lemma outer_measurable (d : ℕ) (w : ℝ → ℝ) (hw : Measurable w)
    (e : Equiv.Perm (Fin (k+n))) (x : Tuple k) (a : Tuple m) :
    Measurable (fun z : Tuple n => outside d w a (place e x z)) := by
  have g : Measurable (fun b : Tuple (k+n) => outside d w a b) := by
    unfold outside
    have t : Measurable (fun b : Tuple (k+n) => residual w a b) := by
      simp only [residual,density,det_vandermonde,links]
      fun_prop
    exact Measurable.ite (fits_open d a _).measurableSet t measurable_const
  exact g.comp (measurable_pi_iff.mpr (measurable_placed e x))

lemma outer_bound (d : ℕ) (w : ℝ → ℝ) (e : Equiv.Perm (Fin (k+n))) (x : Tuple k)
    (a : Tuple m) (z : Tuple n) :
    ‖outside d w a (place e x z)‖ ≤ (∏ i, tailWeight (2*(k+n)) w (a i)) *
      ((∏ j, tailWeight (2*(m+(k+n)-1)) w (x j)) * ∏ j, tailWeight (2*(m+(k+n)-1)) w (z j)) := by
  apply (outside_bound d w a _).trans_eq
  congr 1
  let f (i : Fin (k+n)) := tailWeight (2*(m+(k+n)-1)) w (Fin.append x z i)
  change (∏ i, f (e i)) = _
  rw [Equiv.prod_comp e f,Fin.prod_univ_add]
  simp [f]

lemma outer_majorant (w : ℝ → ℝ) (x : Tuple k)
    (moment : ∀ i ≤ 2*(m+(k+n)-1), Integrable (fun z : ℝ => z^i * w z)) :
    Integrable (fun z : Tuple n => (∏ j, tailWeight (2*(m+(k+n)-1)) w (x j)) *
      ∏ j, tailWeight (2*(m+(k+n)-1)) w (z j)) := by
  apply Integrable.const_mul
  exact Integrable.fintype_prod (μ := fun _ => volume) (f := fun _ => tailWeight _ w)
    (fun _ => moment_weight w moment)

theorem outer_continuous (d : ℕ) (w : ℝ → ℝ) (hw : Measurable w)
    (e : Equiv.Perm (Fin (k+n))) (x : Tuple k) (a : Tuple m)
    (moment : ∀ i ≤ 2*(m+(k+n)-1), Integrable (fun z : ℝ => z^i * w z))
    (hc : ∀ i, ContinuousAt w (a i)) : ContinuousAt (outerIntegral d w e x) a := by
  let f := tailWeight (2*(k+n)) w
  let C := (∏ i, f (a i)) + 1
  have q (i) : ContinuousAt (fun v : Tuple m => w (v i)) a :=
    (hc i).tendsto.comp (continuous_apply i).continuousAt
  have ht : ContinuousAt (fun v : Tuple m => ∏ i, f (v i)) a :=
    tendsto_finsetProd _ fun i _ =>
      ((continuousAt_const.add (continuous_apply i).continuousAt.abs).pow _).mul
        (q i).abs
  unfold outerIntegral
  refine continuousAt_of_dominated
    (Eventually.of_forall fun v => (outer_measurable d w hw e x v).aestronglyMeasurable) ?_
    ((outer_majorant w x moment).const_mul C) (Eventually.of_forall fun z => outside_at d w a _ hc)
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one _))] with v hv
  refine Eventually.of_forall fun z => (outer_bound d w e x v z).trans ?_
  exact mul_le_mul_of_nonneg_right hv.le (mul_nonneg
    (prod_nonneg fun _ _ => by unfold tailWeight; positivity)
    (prod_nonneg fun _ _ => by unfold tailWeight; positivity))

#print axioms outer_continuous
end Extraction

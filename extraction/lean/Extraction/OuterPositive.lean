import Extraction.OuterIntegral

noncomputable section
namespace Extraction
open MeasureTheory Matrix Finset Filter Topology
variable {m k n : ℕ}

lemma place_continuous (e : Equiv.Perm (Fin (k+n))) (x : Tuple k) :
    Continuous (fun z : Tuple n => place e x z) := by
  apply continuous_pi
  intro i
  simp only [place,Function.comp_apply]
  generalize e i = j
  induction j using Fin.addCases
  · simp only [Fin.append_left]; exact continuous_const
  · simp only [Fin.append_right]; exact continuous_apply _

lemma outside_nonneg (d : ℕ) (w : ℝ → ℝ) (hn : ∀ t, 0 ≤ w t) (a : Tuple m) (b : Tuple n) :
    0 ≤ outside d w a b := by
  unfold outside
  split
  · exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (prod_nonneg fun _ _ => hn _))
      (sq_nonneg _)) (prod_nonneg fun _ _ => hn _)
  · exact le_rfl

theorem outer_positive (d : ℕ) (w : ℝ → ℝ) (hw : Measurable w) (hn : ∀ t, 0 ≤ w t)
    {J : Set ℝ} (o : IsOpen J) (hp : ∀ t ∈ J, 0 < w t)
    (e : Equiv.Perm (Fin (k+n))) (x : Tuple k) (a : Tuple m)
    (moment : ∀ i ≤ 2*(m+(k+n)-1), Integrable (fun z : ℝ => z^i * w z))
    (aj : ∀ i, a i ∈ J) (z : Tuple n) (fit : Fits d a (place e x z))
    (zj : ∀ j, place e x z j ∈ J) : 0 < outerIntegral d w e x a := by
  have g : Integrable (fun y : Tuple n => outside d w a (place e x y)) :=
    ((outer_majorant w x moment).const_mul (∏ i, tailWeight (2*(k+n)) w (a i))).mono'
      (outer_measurable d w hw e x a).aestronglyMeasurable
      (Eventually.of_forall (outer_bound d w e x a))
  have p := ((fits_open d a (k+n)).inter (pack_open (k+n) o)).preimage (place_continuous e x)
  have f : (place e x ⁻¹' ({b : Tuple (k+n) | Fits d a b} ∩ pack (k+n) J)).Nonempty :=
    ⟨z,fit,fit.1,zj⟩
  rw [outerIntegral,integral_pos_iff_support_of_nonneg (fun _ => outside_nonneg d w hn a _) g]
  apply lt_of_lt_of_le (p.measure_pos volume f)
  apply measure_mono
  intro y hy
  have h : Fits d a (place e x y) := hy.1
  rw [Function.mem_support,outside,if_pos h]
  refine (residual_pos w (fun i => hp _ (aj i)) (fun j => hp _ (hy.2.2 j)) h.1.injective ?_).ne'
  intro i j
  have r := h.2 i j
  split at r
  · exact r.ne
  · exact r.ne'

#print axioms outer_positive
end Extraction

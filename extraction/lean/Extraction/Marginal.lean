import Extraction.Envelope

noncomputable section
namespace Extraction
open MeasureTheory Matrix Finset Filter Topology
variable {m n : ℕ}

def tailWeight (s : ℕ) (w : ℝ → ℝ) (x : ℝ) := (1+|x|)^s * |w x|

lemma moment_weight {s : ℕ} (w : ℝ → ℝ)
    (h : ∀ i ≤ s, Integrable (fun x : ℝ => x^i * w x)) :
    Integrable (tailWeight s w) := by
  have g : Integrable (fun x => ∑ i ∈ range (s+1),
      |x^i * w x| * (s.choose i : ℝ)) :=
    integrable_finsetSum _ fun i hi => (h i (by have := mem_range.mp hi; omega)).abs.mul_const _
  convert g using 1
  funext x
  unfold tailWeight
  rw [add_comm,add_pow,sum_mul]
  exact sum_congr rfl fun i _ => by rw [abs_mul,abs_pow,one_pow]; ring

/-- Fixed labels occupy the first m slots. The permutation places them
among the integration variables in the desired rank order. -/
def place (e : Equiv.Perm (Fin (m+n))) (x : Fin m → ℝ) (z : Fin n → ℝ) :=
  Fin.append x z ∘ e

lemma placed_bound (w : ℝ → ℝ) (e : Equiv.Perm (Fin (m+n))) (x : Fin m → ℝ) (z : Fin n → ℝ) :
    ‖density w (place e x z)‖ ≤
      (∏ i, tailWeight (2*(m+n-1)) w (x i)) * ∏ j, tailWeight (2*(m+n-1)) w (z j) := by
  apply (density_bound w _).trans_eq
  let f (i : Fin (m+n)) := tailWeight (2*(m+n-1)) w (Fin.append x z i)
  change (∏ i, f (e i)) = _
  rw [Equiv.prod_comp e f,Fin.prod_univ_add]
  simp [f]

/-- Dominating function for marginal integrals. The cut may depend on the
fixed positions, as for the interval constraints in an ordered sample. -/
theorem marginal_continuous {T : Type} [TopologicalSpace T] [FirstCountableTopology T]
    (w : ℝ → ℝ) (e : Equiv.Perm (Fin (m+n))) (x : T → Fin m → ℝ) (t : T)
    (cut : T → Set (Fin n → ℝ))
    (moment : ∀ i ≤ 2*(m+n-1), Integrable (fun z : ℝ => z^i * w z))
    (ht : ContinuousAt (fun u => ∏ i, tailWeight (2*(m+n-1)) w (x u i)) t)
    (meas : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable
      ((cut u).indicator (fun z => density w (place e (x u) z))) volume)
    (point : ∀ᵐ z ∂volume, ContinuousAt (fun u =>
      (cut u).indicator (fun y => density w (place e (x u) y)) z) t) :
    ContinuousAt (fun u => ∫ z, (cut u).indicator (fun y => density w (place e (x u) y)) z) t := by
  let f := tailWeight (2*(m+n-1)) w
  let C := (∏ i, f (x t i)) + 1
  have g : Integrable (fun z : Fin n → ℝ => ∏ j, f (z j)) volume :=
    Integrable.fintype_prod (μ := fun _ => volume) (f := fun _ => f) (fun _ => moment_weight w moment)
  refine continuousAt_of_dominated meas ?_ (g.const_mul C) point
  have ev : ∀ᶠ u in 𝓝 t, (∏ i, f (x u i)) < C :=
    ht.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [ev] with u hu
  refine Eventually.of_forall fun z => ?_
  have h := (placed_bound w e (x u) z).trans (mul_le_mul_of_nonneg_right hu.le
    (prod_nonneg fun j _ => by unfold tailWeight; positivity))
  by_cases a : z ∈ cut u
  · rw [Set.indicator_of_mem a]; exact h
  · rw [Set.indicator_of_notMem a,norm_zero]; exact (norm_nonneg _).trans h

#print axioms marginal_continuous
end Extraction

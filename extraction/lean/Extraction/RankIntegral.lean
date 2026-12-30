import Extraction.Ordered
import Extraction.Marginal

noncomputable section
namespace Extraction
open MeasureTheory Matrix Finset Filter Topology
open scoped Classical
variable {m n : ℕ}

lemma measurable_placed (e : Equiv.Perm (Fin (m+n))) (x : Fin m → ℝ) (i : Fin (m+n)) :
    Measurable (fun z : Fin n → ℝ => place e x z i) := by
  simp only [place,Function.comp_apply]
  generalize e i = j
  induction j using Fin.addCases
  · simp only [Fin.append_left]; exact measurable_const
  · simp only [Fin.append_right]; exact measurable_pi_apply _

def chamber (e : Equiv.Perm (Fin (m+n))) (x : Fin m → ℝ) :=
  {z : Fin n → ℝ | StrictMono (place e x z)}

lemma measurable_chamber (e : Equiv.Perm (Fin (m+n))) (x : Fin m → ℝ) :
    MeasurableSet (chamber e x) := by
  have eq : chamber e x = ⋂ i, ⋂ j, ⋂ (_ : i < j),
      {z : Fin n → ℝ | place e x z i < place e x z j} := by
    ext z
    simp only [chamber,Set.mem_setOf_eq,Set.mem_iInter]
    exact ⟨fun h i j hij => h hij,fun h i j hij => h i j hij⟩
  rw [eq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_placed e x i) (measurable_placed e x j)

theorem rank_integral_continuous {T : Type} [TopologicalSpace T] [FirstCountableTopology T]
    (w : ℝ → ℝ) (hw : Measurable w) (e : Equiv.Perm (Fin (m+n))) (x : T → Fin m → ℝ) (t : T)
    (moment : ∀ i ≤ 2*(m+n-1), Integrable (fun z : ℝ => z^i * w z))
    (hx : ∀ i, ContinuousAt (fun u => x u i) t)
    (hc : ∀ i, ContinuousAt (fun u => w (x u i)) t) :
    ContinuousAt (fun u => ∫ z : Fin n → ℝ, ordered w (place e (x u) z)) t := by
  have eq (u : T) : (fun z : Fin n → ℝ => ordered w (place e (x u) z)) =
      (chamber e (x u)).indicator (fun z => density w (place e (x u) z)) := by
    ext z
    by_cases h : StrictMono (place e (x u) z) <;> simp [ordered,Set.indicator,chamber,h]
  simp_rw [eq]
  apply marginal_continuous w e x t (fun u => chamber e (x u)) moment
  · exact tendsto_finsetProd _ fun i _ =>
      ((continuousAt_const.add (hx i).abs).pow _).mul (hc i).abs
  · refine Eventually.of_forall fun u => ?_
    have h := measurable_placed e (x u)
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ (measurable_chamber _ _)
    simp only [density,det_vandermonde]
    fun_prop
  · refine Eventually.of_forall fun z => ?_
    simp_rw [← eq]
    apply ordered_at
    · intro i
      simp only [place,Function.comp_apply]
      generalize e i = j
      induction j using Fin.addCases
      · simp only [Fin.append_left]; exact hx _
      · simp only [Fin.append_right]; exact continuousAt_const
    · intro i
      simp only [place,Function.comp_apply]
      generalize e i = j
      induction j using Fin.addCases
      · simp only [Fin.append_left]; exact hc _
      · simp only [Fin.append_right]; exact continuousAt_const

#print axioms rank_integral_continuous
end Extraction

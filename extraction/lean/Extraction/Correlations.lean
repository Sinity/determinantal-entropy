import Extraction.Down

noncomputable section
namespace Extraction
open MeasureTheory List Filter

def normalizedTop (I : List Bool) (w : ℝ → ℝ) (n : ℕ) (a : Tuple n) :=
  (totalMass I.length w)⁻¹ * marginal I w a

/-- Symmetrize the ordered marginal, then integrate out one point at
a time, dividing by the number of unlabelled points. -/
def correlations (I : List Bool) (w : ℝ → ℝ) (n : ℕ) : Tuple n → ℝ :=
  if n ≤ I.count true then contractDown (normalizedTop I w) (I.count true - n) n else 0

lemma correlations_top (I : List Bool) (w : ℝ → ℝ) :
    correlations I w (I.count true) = normalizedTop I w (I.count true) := by
  simp [correlations,contractDown]

lemma correlations_contract (I : List Bool) (w : ℝ → ℝ) (j : ℕ) (hj : j < I.count true)
    (a : Tuple j) :
    (∫ x : ℝ, correlations I w (j+1) (Fin.cons x a)) =
      ((I.count true : ℝ) - j) * correlations I w j a := by
  rw [correlations,if_pos (show j+1 ≤ I.count true from hj),correlations,if_pos hj.le,
    show I.count true-j = (I.count true-(j+1))+1 by omega,contractDown]
  have e : (↑(I.count true-(j+1)) : ℝ)+1 = (I.count true : ℝ)-j := by
    rw [Nat.cast_sub hj]
    push_cast
    ring
  rw [e,mul_div_cancel₀ _ (sub_pos.mpr (by exact_mod_cast hj : (j : ℝ) < I.count true)).ne']

lemma correlations_integral (I : List Bool) (w : ℝ → ℝ) (hw : Measurable w)
    (moment : ∀ i ≤ 2*(I.length-1), Integrable (fun z : ℝ => z^i * w z))
    (mass : 0 < totalMass I.length w) (j : ℕ) (hj : j ≤ I.count true) :
    Measurable (correlations I w j) ∧ Integrable (correlations I w j) ∧
      (((I.count true-j).factorial : ℝ) * ∫ a, correlations I w j a) =
        ((I.count true).factorial : ℝ) := by
  obtain ⟨hm,hi,g⟩ := marginal_law I w hw moment
  have len : j + (I.count true - j) = I.count true := by omega
  have m : Measurable (normalizedTop I w (j+(I.count true-j))) := by
    rw [len]
    exact hm.const_mul _
  have i : Integrable (normalizedTop I w (j+(I.count true-j))) := by
    rw [len]
    exact hi.const_mul _
  obtain ⟨p,q,f⟩ := down_mass _ _ _ m i
  rw [correlations,if_pos hj]
  refine ⟨p,q,?_⟩
  rw [f,len]
  unfold normalizedTop
  rw [integral_const_mul,g,mul_comm _ (totalMass _ _),inv_mul_cancel_left₀ mass.ne']

lemma correlations_empty (I : List Bool) (w : ℝ → ℝ) (hw : Measurable w)
    (moment : ∀ i ≤ 2*(I.length-1), Integrable (fun z : ℝ => z^i * w z))
    (mass : 0 < totalMass I.length w) (a : Tuple 0) : correlations I w 0 a = 1 := by
  have h := (correlations_integral I w hw moment mass 0 (Nat.zero_le _)).2.2
  haveI : IsProbabilityMeasure (volume : Measure (Tuple 0)) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)))
    rw [Measure.pi_of_empty]
    infer_instance
  have e : (∫ z, correlations I w 0 z) = correlations I w 0 a := by
    rw [show correlations I w 0 = (fun _ => correlations I w 0 a) by
      funext z; exact congrArg _ (Subsingleton.elim z a)]
    simp
  rw [Nat.sub_zero,e] at h
  exact mul_left_cancel₀ (by positivity : ((I.count true).factorial : ℝ) ≠ 0) (h.trans (mul_one _).symm)

#print axioms correlations_integral
#print axioms correlations_empty
end Extraction

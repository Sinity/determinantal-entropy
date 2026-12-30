import Extraction.Kept

noncomputable section
namespace Extraction
open MeasureTheory Set List
variable {j m : ℕ}

def suffix (h : j ≤ m) (a : Tuple m) : Tuple j :=
  fun i => a ⟨m-j+i.val,by omega⟩

lemma suffix_measurable (h : j ≤ m) : Measurable (suffix h) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

lemma suffix_step (h : j < m) (a : Tuple m) :
    Fin.tail (suffix (show j+1 ≤ m from h) a) = suffix h.le a := by
  funext i
  change a ⟨m-(j+1)+(i.val+1),_⟩ = a ⟨m-j+i.val,_⟩
  congr 1
  apply Fin.ext
  simp only
  omega

lemma lift_event (I : List Bool) (w : ℝ → ℝ) (hw : Measurable w)
    (moment : ∀ i ≤ 2*(I.length-1), Integrable (fun z : ℝ => z^i * w z))
    (mass : 0 < totalMass I.length w) (h : j < I.count true)
    (S : Set (Tuple j)) (hs : MeasurableSet S) :
    (∫ a in (Fin.tail : Tuple (j+1) → Tuple j) ⁻¹' S, correlations I w (j+1) a) =
      ((I.count true : ℝ)-j) * ∫ a in S, correlations I w j a := by
  have t : Measurable (Fin.tail : Tuple (j+1) → Tuple j) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  obtain ⟨g,i,_⟩ := correlations_integral I w hw moment mass (j+1) h
  have q := (cons_integral _ (g.indicator (t hs)) (i.indicator (t hs))).2.2
  rw [← integral_indicator (t hs),← q,← integral_indicator hs,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  by_cases ha : a ∈ S <;> simp [Set.indicator,mem_preimage,ha,correlations_contract I w j h]

theorem suffix_event (I : List Bool) (w : ℝ → ℝ) (hw : Measurable w)
    (moment : ∀ i ≤ 2*(I.length-1), Integrable (fun z : ℝ => z^i * w z))
    (mass : 0 < totalMass I.length w) (h : j ≤ I.count true)
    (S : Set (Tuple j)) (hs : MeasurableSet S) :
    (∫ a in suffix h ⁻¹' S, correlations I w (I.count true) a) =
      ((I.count true-j).factorial : ℝ) * ∫ a in S, correlations I w j a := by
  induction h using Nat.decreasingInduction with
  | self =>
    have e : suffix (le_refl (I.count true)) = id := by
      funext a i
      simp [suffix]
    simp [e]
  | @of_succ j hj ih =>
    have t : Measurable (Fin.tail : Tuple (j+1) → Tuple j) :=
      measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    have eq : suffix hj.le ⁻¹' S = suffix (show j+1 ≤ I.count true from hj) ⁻¹' (Fin.tail ⁻¹' S) := by
      ext a
      simp only [mem_preimage,suffix_step hj]
    rw [eq,ih _ (t hs),lift_event I w hw moment mass hj S hs,
      show I.count true-j = (I.count true-(j+1))+1 by omega,Nat.factorial_succ]
    push_cast
    rw [Nat.cast_sub hj]
    push_cast
    ring

#print axioms suffix_event
end Extraction

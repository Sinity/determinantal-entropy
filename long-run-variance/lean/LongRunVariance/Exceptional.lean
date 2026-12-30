import LongRunVariance.SuffixMGF

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset
open scoped NNReal
variable {m : ℕ}

def penalty (b R : ℝ) (ξ : Fin m → ℝ) := ∑ i, excess b R ξ i

lemma penalty_integrable (q : Fin m → ℝ≥0) (b R : ℝ) :
    Integrable (penalty b R) (normals q) :=
  integrable_finsetSum _ fun i _ => excess_int q b R i

lemma penalty_nonneg (b R : ℝ) (ξ : Fin m → ℝ) : 0 ≤ penalty b R ξ :=
  sum_nonneg fun _ _ => by unfold excess; positivity

theorem penalty_large {b : ℝ} (hb : 0 ≤ b) (R : ℝ) (ξ : Fin m → ℝ)
    (i : Fin m) (h : 1/R ≤ |tilt ξ i|) : 1 ≤ penalty b R ξ := by
  apply le_trans _ (single_le_sum (f := excess b R ξ) (fun _ _ => by unfold excess; positivity)
    (mem_univ i))
  have g : 1 ≤ exp (-b/R)*exp (b*|tilt ξ i|) := by
    rw [← exp_add,one_le_exp_iff]
    rw [neg_div,add_comm,← sub_eq_add_neg,sub_nonneg]
    simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left h hb
  apply g.trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rcases le_total 0 (tilt ξ i) with e|e
  · rw [abs_of_nonneg e]; exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos e,mul_neg,neg_mul]; exact le_add_of_nonneg_left (exp_pos _).le

theorem penalty_mean (q : Fin m → ℝ≥0) {V : ℝ} (v : ∑ i, (q i:ℝ) ≤ V)
    (b R : ℝ) :
    (∫ ξ, penalty b R ξ ∂normals q) ≤ m*(2*exp (-b/R+V*b^2/2)) := by
  unfold penalty
  rw [integral_finsetSum _ (fun i _ => excess_int q b R i)]
  apply (sum_le_sum (s := univ) (fun i _ => excess_mean q v b R i)).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem average_lower (q : Fin m → ℝ≥0) {V : ℝ} (v : ∑ i, (q i:ℝ) ≤ V)
    {b R B D : ℝ} (hb : 0 ≤ b) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (f : (Fin m → ℝ) → ℝ) (hf : Integrable f (normals q))
    (small : ∀ ξ, (∀ i, |tilt ξ i| ≤ 1/R) → -B ≤ f ξ)
    (large : ∀ ξ, -D ≤ f ξ) :
    -B - D*(m*(2*exp (-b/R+V*b^2/2))) ≤ ∫ ξ, f ξ ∂normals q := by
  have g (ξ) : -B-D*penalty b R ξ ≤ f ξ := by
    by_cases h : ∀ i, |tilt ξ i| ≤ 1/R
    · exact (sub_le_self _ (mul_nonneg hD (penalty_nonneg _ _ _))).trans (small ξ h)
    push Not at h
    obtain ⟨i,hi⟩ := h
    linarith [large ξ,le_mul_of_one_le_right hD (penalty_large hb R ξ i hi.le)]
  have t := (penalty_integrable q b R).const_mul D
  have u := integral_mono ((integrable_const (-B)).sub t) hf g
  simp only [Pi.sub_apply] at u
  rw [integral_sub (integrable_const _) t,integral_const,probReal_univ,one_smul,integral_const_mul] at u
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (penalty_mean q v b R) hD) _).trans u

#print axioms average_lower
end
end LongRunVariance.Symbol.Propagation

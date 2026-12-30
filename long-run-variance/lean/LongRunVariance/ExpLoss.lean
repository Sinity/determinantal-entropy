import LongRunVariance.Complete
import LongRunVariance.Tail

open MeasureTheory ProbabilityTheory Real Filter
noncomputable section
namespace LongRunVariance

/-- Sufficient exponential slack at the clipping threshold. The proof uses
log n ≤ n, so no asymptotic comparison of logarithms is needed here. -/
lemma polynomial_cost {t B r C E : ℝ} (ht : 0 < t) (hl : 1 ≤ log t)
    (hc : 1 ≤ C) (hB : B^2 ≤ C*t*log t^4)
    (hr : 9*log t ≤ r*B) (he : E ≤ t^3) :
    B^2 * exp (-r*B) * E ≤ C/t := by
  have hc' : 0 < C := by linarith
  have hl' : 0 < log t := by linarith
  have h : exp (-r*B) ≤ (t^9)⁻¹ := by
    rw [neg_mul,exp_neg]
    apply (inv_le_inv₀ (exp_pos _) (by positivity : 0 < t^9)).mpr
    rw [← exp_log (by positivity : 0 < t^9), exp_le_exp, log_pow]
    norm_num only [Nat.cast_ofNat]
    exact hr
  calc
    _ ≤ B^2 * exp (-r*B) * t^3 := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ C*t*log t^4 * (t^9)⁻¹ * t^3 := by gcongr
    _ ≤ C*t*t^4 * (t^9)⁻¹ * t^3 := by gcongr; exact log_le_self ht.le
    _ = C/t := by field_simp

/-- Quantities needed from the unbounded signed-process construction.
Index the even lengths in the paper by their half-length. -/
def MomentFamily (C : ℝ) (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → ∃ (μ : Measure Path) (B r v p : ℝ), IsProbabilityMeasure μ ∧
    Admissible μ (fun i x => x i) ∧ SignSymmetric μ ∧
    0 < B ∧ (∃ k : ℤ, B = k + 1/2) ∧ B^2 ≤ C*n*log n^4 ∧
    9*log n ≤ r*B ∧ Integrable (fun x : Path => exp (r*|x 0|)) μ ∧
    (∫ x, exp (r*|x 0|) ∂μ) ≤ (n:ℝ)^3 ∧
    Var[fun x : Path => x 0; μ] = v+2*p ∧ (∫ x, pairSq x ∂μ) = 2*v+2*p ∧
    v ≤ C/n ∧ v+2*p ≤ C*n*log n^3

theorem main_of_moments {C : ℝ} {N : ℕ} (hc : 1 ≤ C) (h : MomentFamily C N) :
    MainStatement := by
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1))
  apply main_of_raw (N := max (max M N) 1) hc
  intro n hn
  have hl : 1 ≤ log n := hM n (by omega)
  have ht : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨μ,B,r,v,p,hμ,ha,hs,hb,hb',hsq,hr,hi,he,h1,h2,hv,hp⟩ := h n (by omega)
  haveI : IsProbabilityMeasure μ := hμ
  exact ⟨μ,B,v,hμ,ha,hs,hb.le,hb',hsq,rate_of_two ha h1 h2,hv,h1.trans_le hp,
    (clip_loss ha hs hb hb' (by linarith : 2 ≤ r*B) hi).trans
      (polynomial_cost ht hl hc hsq hr he)⟩

#print axioms main_of_moments
end LongRunVariance

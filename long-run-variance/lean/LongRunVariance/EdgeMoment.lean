import LongRunVariance.EdgeScale
import LongRunVariance.SiteBounds

noncomputable section
namespace LongRunVariance.Symbol
open Real

lemma half_sum {p f : ℤ → ℝ} {C : ℝ} (h : HasSum p 1) (hp : ∀ i, 0 ≤ p i)
    (hc : 0 ≤ C) (hf : ∀ i, 0 ≤ f i) (le : ∀ i, f i ≤ C * p (halfIndex i)) :
    ∃ a ≤ 3*C, HasSum f a := by
  let g (z : Fin 3 × ℤ) := C * p z.2
  have hg : HasSum g (3*C) := by
    simpa [g] using cross_sum (hasSum_fintype (fun _ : Fin 3 => C)) h
  have hs := hg.summable.comp_injective half_injective
  have t := Summable.of_nonneg_of_le hf le hs
  have b := tsum_comp_le_tsum_of_inj hg.summable
    (fun z => mul_nonneg hc (hp z.2)) half_injective
  exact ⟨_,(t.tsum_le_tsum le hs).trans (b.trans_eq hg.tsum_eq),t.hasSum⟩

/-- An edge law proportional to cosh(i/L)^(-N) satisfies both required
upper estimates, with no comparison between sums and integrals. -/
theorem edge_estimates {p : ℤ → ℝ} {L N c : ℝ} (hl : 0 < L) (hn : 1 ≤ N)
    (hc : 0 ≤ c) (h : HasSum p 1) (law : ∀ i, p i = c / cosh ((i:ℝ)/L) ^ N) :
    (∀ i, 0 ≤ p i) ∧ (∀ i, p (-i) = p i) ∧
    (∃ u ≤ 24*L^2/N, HasSum (fun i => p i * (i:ℝ)^2) u) ∧
    ∃ b ≤ 3*(2:ℝ)^N, ExpBound p (fun i => (i:ℝ)) (N/(2*L)) b := by
  have nh : 0 < N := by linarith
  have hp (i) : 0 ≤ p i := by rw [law]; exact div_nonneg hc (Real.rpow_nonneg (cosh_pos _).le _)
  have both (i : ℤ) :
      p i * (N*(|(i:ℝ)|/L)^2/8) ≤ p (halfIndex i) ∧
      p i * exp (N*(|(i:ℝ)|/L/2)) ≤ (2:ℝ)^N * p (halfIndex i) := by
    have le : |(halfIndex i : ℝ)/L| ≤ |(i:ℝ)|/L/2 := by
      rw [abs_div,abs_of_pos hl]
      have ht : 2*|(halfIndex i : ℝ)| ≤ |(i:ℝ)| := by exact_mod_cast half_abs i
      field_simp
      linarith
    obtain ⟨a,b⟩ := cosh_half hn le
    rw [show |(i:ℝ)|/L = |(i:ℝ)/L| by rw [abs_div,abs_of_pos hl],cosh_abs] at a b
    rw [law,law]
    have cp := Real.rpow_pos_of_pos (cosh_pos ((i:ℝ)/L)) N
    have cq := Real.rpow_pos_of_pos (cosh_pos ((halfIndex i : ℝ)/L)) N
    rw [abs_div,abs_of_pos hl] at a b
    constructor
    · rw [div_mul_eq_mul_div,div_le_div_iff₀ cp cq]
      nlinarith only [mul_le_mul_of_nonneg_left a hc]
    · rw [div_mul_eq_mul_div,← mul_div_assoc ((2:ℝ)^N) c,div_le_div_iff₀ cp cq]
      nlinarith only [mul_le_mul_of_nonneg_left b hc]
  refine ⟨hp,fun i => by rw [law,law,Int.cast_neg,neg_div,cosh_neg],?_,?_⟩
  · rw [show 24*L^2/N = 3*(8*L^2/N) by ring]
    apply half_sum h hp (by positivity) (fun i => mul_nonneg (hp i) (sq_nonneg _))
    intro i
    have t := mul_le_mul_of_nonneg_left (both i).1 (by positivity : 0 ≤ 8*L^2/N)
    apply le_trans _ t
    rw [div_pow,sq_abs]
    exact le_of_eq (by field_simp)
  · apply half_sum h hp (by positivity) (fun i => mul_nonneg (abs_nonneg _) (exp_pos _).le)
    intro i
    rw [abs_of_nonneg (hp i),show N/(2*L)*|(i:ℝ)| = N*(|(i:ℝ)|/L/2) by ring]
    exact (both i).2

#print axioms edge_estimates
end LongRunVariance.Symbol

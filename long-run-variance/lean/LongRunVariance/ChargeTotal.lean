import LongRunVariance.Charge

noncomputable section
namespace LongRunVariance.Symbol
open Real Finset

lemma sum_cost (n : ℕ) {R δ : ℝ} (hr : 0 < R) (hd : 0 ≤ δ)
    (small : δ*(n+1:ℝ)^3*(2+12*R)^2 ≤ 1/17) :
    ∃ a ≤ 1/16, HasSum (cost n R δ) a := by
  obtain ⟨B,hb,h⟩ := slot_bound hr
  have bp : 0 ≤ B := by rw [← h.tsum_eq]; exact tsum_nonneg (residual_pos R)
  let q := δ*(n+1:ℝ)^3*B^2
  have qp : 0 ≤ q := by unfold q; positivity
  have qu : q ≤ 1/17 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp hb 2) (by positivity : 0 ≤ δ*(n+1:ℝ)^3)).trans small
  have qt : q < 1 := by linarith
  have g : HasSum (fun j : ℕ => q^(j+1)) ((1-q)⁻¹*q) := by
    simpa only [pow_succ] using (hasSum_geometric_of_lt_one qp qt).mul_right q
  have e (j : ℕ) : (∑' x : Payload n (j+1), cost n R δ ⟨j,x⟩) = q^(j+1) :=
    (level_sum n j δ h).tsum_eq
  have s : Summable (cost n R δ) := by
    apply (summable_sigma_of_nonneg (cost_pos R hd)).mpr
    refine ⟨fun j => (level_sum n j δ h).summable,?_⟩
    simp_rw [e]
    exact g.summable
  refine ⟨_,?_,s.hasSum⟩
  rw [s.tsum_sigma]
  simp_rw [e]
  rw [g.tsum_eq,inv_mul_eq_div,div_le_iff₀ (by linarith : 0 < 1-q)]
  linarith

/-- Injectivity is for the pair (image, recovery data). No disjointness
between sources and images is required. -/
theorem charge_total {X Y : Type} {W : Y → ℝ} {Z : ℝ} (hw : HasSum W Z)
    (pos : ∀ i, 0 ≤ W i) {n : ℕ} {R δ : ℝ} (hr : 0 < R) (hd : 0 ≤ δ)
    (small : δ*(n+1:ℝ)^3*(2+12*R)^2 ≤ 1/17)
    (code : X → Y × ChargeCode n) (inj : Function.Injective code)
    (f : X → ℝ) (bound : ∀ x, |f x| ≤ W (code x).1 * cost n R δ (code x).2) :
    Summable f ∧ (∑' x, |f x|) ≤ Z/16 := by
  obtain ⟨a,ha,h⟩ := sum_cost n hr hd small
  have g := cross_sum hw h
  have s := g.summable.comp_injective inj
  have t := Summable.of_nonneg_of_le (fun x => abs_nonneg (f x)) bound s
  have p := tsum_comp_le_tsum_of_inj g.summable
    (fun z => mul_nonneg (pos z.1) (cost_pos R hd z.2)) inj
  have zp : 0 ≤ Z := by rw [← hw.tsum_eq]; exact tsum_nonneg pos
  refine ⟨t.of_abs,(t.tsum_le_tsum bound s).trans (p.trans (g.tsum_eq.trans_le ?_))⟩
  exact (mul_le_mul_of_nonneg_left ha zp).trans_eq (by ring)

#print axioms charge_total
end LongRunVariance.Symbol

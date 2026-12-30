import LongRunVariance.ChargeRate

noncomputable section
namespace LongRunVariance.Symbol
open Real Finset

lemma good_product {I : Type} (s : Finset I) (f : I → ℝ)
    (h : ∑ i ∈ s, |f i - 1| ≤ 1/2) :
    1 - ∑ i ∈ s, |f i - 1| ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha] at h ⊢
    rw [prod_insert ha]
    have hn : 0 ≤ ∑ i ∈ s, |f i - 1| := sum_nonneg fun _ _ => abs_nonneg _
    have hp := abs_nonneg (f a-1)
    have hl := neg_le_abs (f a-1)
    have g := mul_le_mul (show 1-|f a-1| ≤ f a by linarith) (ih (by linarith))
      (by linarith) (by linarith)
    nlinarith [mul_nonneg hp hn]

def Charged {X Y : Type} (n : ℕ) (W : Y → ℝ) (f : X → ℝ) : Prop :=
  ∃ code : X → Y × ChargeCode n, Function.Injective code ∧
    ∀ x, |f x| ≤ W (code x).1 * cost n (100*log n) (((n:ℝ)^800)⁻¹) (code x).2

lemma Charged.bound {X Y : Type} {n : ℕ} (hn : 2 ≤ n) {W : Y → ℝ} {Z : ℝ}
    (hw : HasSum W Z) (pos : ∀ i, 0 ≤ W i) {f : X → ℝ} (h : Charged n W f) :
    |∑' x, f x| ≤ Z/16 := by
  obtain ⟨code,inj,b⟩ := h
  have t : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have l := Real.log_pos (by linarith : 1 < (n:ℝ))
  obtain ⟨s,a⟩ := charge_total hw pos (by positivity) (by positivity) (small_cost t) code inj f b
  simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm s.norm).trans
    (by simpa only [Real.norm_eq_abs] using a : (∑' x, ‖f x‖) ≤ Z/16)

/-- Compare the two separately encoded sources of loss with the same
sum of all nonempty baselines. Only one-sided control of the empty
record and a lower bound for good products are needed. -/
theorem positive_of_charges {Y G B X : Type} {n : ℕ} (hn : 2 ≤ n)
    {W : Y → ℝ} {Z : ℝ} (hw : HasSum W Z) (pos : ∀ i, 0 ≤ W i) (hz : 0 < Z)
    {good g : G → ℝ} {bad : B → ℝ} {loss : X → ℝ} {empty M : ℝ}
    (base : Z = (∑' i, good i) + ∑' i, bad i)
    (actual : M = (∑' i, g i) + empty + ∑' i, loss i)
    (hg : Summable good) (hs : Summable g) (nonneg : ∀ i, 0 ≤ good i)
    (test : ∀ i, ∃ (m : ℕ) (f : Fin m → ℝ), (∑ j, |f j-1|) ≤ 1/2 ∧
      g i = good i * ∏ j, f j)
    (he : -(Z/4) ≤ empty) (hb : Charged n W bad) (hx : Charged n W loss) :
    0 < M := by
  have cmp (i) : good i * (1/2) ≤ g i := by
    obtain ⟨m,f,h,e⟩ := test i
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith [good_product univ f h]) (nonneg _)
  have a := (hg.mul_right (1/2)).tsum_le_tsum cmp hs
  rw [tsum_mul_right] at a
  linarith [(abs_le.mp (hb.bound hn hw pos)).2,(abs_le.mp (hx.bound hn hw pos)).1]

#print axioms positive_of_charges
end LongRunVariance.Symbol

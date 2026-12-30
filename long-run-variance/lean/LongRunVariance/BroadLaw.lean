import LongRunVariance.Broad
import LongRunVariance.StepTail

noncomputable section
namespace LongRunVariance.Symbol
open Real MeasureTheory Filter Finset

def raw (T : ℝ) (i : ℤ) := smooth (step i/T)
def Z (T : ℝ) := ∑' i, raw T i
def broad (T : ℝ) (i : ℤ) := raw T i / Z T
def lower : ℝ := exp (-2)*smooth 0
def upper : ℝ := ∫ t, major t

lemma lower_pos : 0 < lower := mul_pos (exp_pos _) (smooth_pos _)
lemma upper_pos : 0 < upper := by
  have g := (smooth_bounds 0).2
  rw [abs_zero,neg_zero,exp_zero,one_mul] at g
  exact (smooth_pos _).trans_le g

lemma raw_even (T : ℝ) (i : ℤ) : raw T (-i-1) = raw T i := by
  rw [raw,raw,show step (-i-1) = -step i by simp [step]; ring,neg_div,smooth_even]

lemma raw_tail {T : ℝ} (ht : 0 < T) (i : ℤ) :
    |raw T i| ≤ upper * exp (-|step i|/T) := by
  rw [raw,abs_of_pos (smooth_pos _),mul_comm]
  simpa only [abs_div,abs_of_pos ht,neg_div,upper] using (smooth_bounds (step i/T)).2

lemma raw_sum {T : ℝ} (ht : 0 < T) : HasSum (raw T) (Z T) := by
  obtain ⟨a,_,h⟩ := step_exp ht upper_pos.le (show 0 ≤ 1/(2*T) by positivity)
    (raw_even T) (raw_tail ht)
  have e : (fun i => |raw T i| * exp (0*|step i|)) = raw T := by
    funext i
    rw [zero_mul,exp_zero,mul_one,abs_of_pos (show 0 < raw T i from smooth_pos _)]
  unfold ExpBound at h
  rw [e] at h
  exact h.summable.hasSum

lemma normalizer_lower {T : ℝ} (ht : 1 ≤ T) : T*lower ≤ Z T := by
  have tp : 0 < T := by linarith
  let S := (range ⌈T⌉₊).image (fun n : ℕ => (n:ℤ))
  have card : S.card = ⌈T⌉₊ := by unfold S; rw [card_image_of_injective _ Nat.cast_injective,card_range]
  have low (i : ℤ) (hi : i ∈ S) : lower ≤ raw T i := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    have le : (n:ℝ) < T := Nat.lt_ceil.mp (mem_range.mp hn)
    apply le_trans _ (smooth_bounds (step n/T)).1
    apply mul_le_mul_of_nonneg_right _ (smooth_pos _).le
    apply exp_le_exp.mpr
    rw [abs_div,abs_of_pos tp,step,Int.cast_natCast,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1/2)]
    field_simp
    linarith
  calc
    _ ≤ (⌈T⌉₊:ℝ)*lower := mul_le_mul_of_nonneg_right (Nat.le_ceil _) lower_pos.le
    _ = ∑ _i ∈ S, lower := by simp [card]
    _ ≤ ∑ i ∈ S, raw T i := sum_le_sum low
    _ ≤ Z T := (raw_sum tp).summable.sum_le_tsum S (fun i _ => (smooth_pos _).le)

#print axioms normalizer_lower
end LongRunVariance.Symbol

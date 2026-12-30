import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset

structure JetCap (m : ℕ) (x r C : ℝ) (f : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ m f
  nonneg : 0 ≤ C
  bound : ∀ i ≤ m, r^i * ‖iteratedDeriv i f x‖ ≤ C

namespace JetCap
variable {m : ℕ} {x r A B : ℝ} {f g : ℝ → ℂ}

lemma value (h : JetCap m x r A f) : ‖f x‖ ≤ A := by simpa using h.bound 0 (Nat.zero_le _)

lemma mono (h : JetCap m x r A f) (b : A ≤ B) : JetCap m x r B f :=
  ⟨h.smooth,h.nonneg.trans b,fun i hi => (h.bound i hi).trans b⟩

lemma lower (h : JetCap m x r A f) {i : ℕ} (hi : i ≤ m) : JetCap i x r A f :=
  ⟨h.smooth.of_le (by exact_mod_cast hi),h.nonneg,fun _ hj => h.bound _ (hj.trans hi)⟩

lemma derivative (h : JetCap (m+1) x r A f) (p : 0 < r) : JetCap m x r (A/r) (deriv f) := by
  refine ⟨h.smooth.deriv',div_nonneg h.nonneg p.le,?_⟩
  intro i hi
  rw [← iteratedDeriv_succ',le_div_iff₀ p,mul_right_comm,← pow_succ]
  exact h.bound _ (by omega)

lemma mul (h : JetCap m x r A f) (k : JetCap m x r B g) (p : 0 ≤ r) :
    JetCap m x r (2^m*A*B) (f*g) := by
  refine ⟨h.smooth.mul k.smooth,mul_nonneg (mul_nonneg (by positivity) h.nonneg) k.nonneg,?_⟩
  intro n hn
  rw [iteratedDeriv_mul (h.lower hn).smooth.contDiffAt (k.lower hn).smooth.contDiffAt]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg p n)).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ range (n+1), (n.choose i : ℝ)*A*B := by
      apply sum_le_sum
      intro i hi
      have a : i ≤ n := by simpa only [mem_range,Nat.lt_succ_iff] using hi
      have b := mul_le_mul (h.bound i (a.trans hn)) (k.bound (n-i) (by omega))
        (mul_nonneg (pow_nonneg p _) (norm_nonneg _)) h.nonneg
      rw [norm_mul,norm_mul,Complex.norm_natCast,← pow_mul_pow_sub r a]
      convert mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) (n.choose i)) using 1 <;> ring
    _ = 2^n*A*B := by rw [← sum_mul,← sum_mul,← Nat.cast_sum,Nat.sum_range_choose]; push_cast; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hn) h.nonneg) k.nonneg

#print axioms mul
end JetCap
end
end LongRunVariance.Symbol.Propagation

import LongRunVariance.Stable
import LongRunVariance.OddWalk

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Finset
variable {m : ℕ}

lemma even_walk (hm : Even m) (v : Fin m → ℤ)
    (h : ∀ i, embedOdd (v i/2) = v i) : Even (∑ i, v i) := by
  obtain ⟨k,hk⟩ := hm
  refine ⟨(∑ i, v i/2)+(k:ℤ),?_⟩
  have e : (∑ i, v i) = ∑ i, (2*(v i/2)+1) := sum_congr rfl fun i _ => (h i).symm
  rw [e,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have p : (m:ℤ) = k+k := by exact_mod_cast hk
  rw [p]
  ring

lemma odd_coefficient_zero (hm : Even m) (ls : Fin m → Layer)
    (h : ∀ i k, embedOdd (k/2) ≠ k → (ls i).kernel k = 0)
    (j : ℤ) (hj : ¬ Even j) : coeff j (∏ i, series (ls i).kernel) = 0 := by
  rw [plain_coefficient]
  apply Eq.trans _ (show (∑' _ : Fin m → ℤ, (0:ℂ)) = 0 by simp)
  apply tsum_congr
  intro v
  unfold toEnd
  split
  · rename_i e
    have ne : ¬ ∀ i, embedOdd (v i/2) = v i := fun g => hj (e ▸ even_walk hm v g)
    push Not at ne
    obtain ⟨i,hi⟩ := ne
    unfold walk
    apply prod_eq_zero (mem_univ i)
    simp [bare,h i _ hi]
  · rfl

def IntegerStable (m : ℕ) (A : ℤ → ℝ) (R B : ℝ) :=
  ∀ (θ u : Fin m → ℝ), (∀ i, |θ i| ≤ 1/R) → (∀ i, |u i| ≤ 1/R) →
    ∀ j : ℤ, -B ≤ (coeff (2*j) (∏ i, series
      (fun k => twist (θ i) (onOdd A) k * phase (u i*((k:ℝ)/2))))).re

theorem stable_of_integer {A : ℤ → ℝ} {R B C : ℝ} (hm : Even m) (hb : 0 ≤ B)
    (strip : Strip (onOdd A) R C) (h : IntegerStable m A R B) :
    StableAt m (onOdd A) R B := by
  intro θ u ht hu j
  by_cases p : Even j
  · obtain ⟨k,rfl⟩ := p
    simpa only [two_mul] using h θ u ht hu k
  let ls (i) : Layer := ⟨twist (θ i) (onOdd A),fun _ => 1,(strip _ (ht i)).1,by simp⟩
  have g : ∀ i k, embedOdd (k/2) ≠ k → (shift (ls i) (u i)).kernel k = 0 := by
    intro i k ne
    simp [shift,ls,twist,onOdd,ne]
  have e := odd_coefficient_zero hm (fun i => shift (ls i) (u i)) g j p
  change -B ≤ (coeff j (∏ i, series (shift (ls i) (u i)).kernel)).re
  rw [e,Complex.zero_re]
  exact neg_nonpos.mpr hb

#print axioms stable_of_integer
end
end LongRunVariance.Symbol.Propagation

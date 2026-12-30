import LongRunVariance.Plain
import LongRunVariance.Tilt

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Finset
variable {m : ℕ}

def phase (x : ℝ) : ℂ := Complex.exp (x * Complex.I)
lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := by simp [phase]

def shift (l : Layer) (u : ℝ) : Layer where
  kernel i := l.kernel i * phase (u*((i:ℝ)/2))
  diagonal := l.diagonal
  contract := l.contract
  finite := Summable.of_norm_bounded l.finite.norm (by intro i; simp [norm_mul,phase_norm])

def argument (v : Fin m → ℤ) (ξ : Fin m → ℝ) :=
  ∑ i, ξ i * ((partialSums v i:ℤ):ℝ)/2

lemma phase_product (v : Fin m → ℤ) (ξ : Fin m → ℝ) :
    (∏ i, phase (tilt ξ i*((v i:ℝ)/2))) = phase (argument v ξ) := by
  have p (i) : partialSums (fun j => (v j:ℝ)/2) i = ((partialSums v i:ℤ):ℝ)/2 := by
    simp [partialSums,Int.cast_sum,sum_div]
  simp only [phase,← Complex.exp_sum,← sum_mul,← Complex.ofReal_sum]
  have e := tilt_identity ξ (fun j => (v j:ℝ)/2)
  simp_rw [p] at e
  rw [← e]
  simp only [argument,mul_div_assoc]

def frequency (ls : Fin m → Layer) (j : ℤ) (ξ : Fin m → ℝ) :=
  coeff j (∏ i, series (shift (ls i) (tilt ξ i)).kernel)

theorem frequency_sum (ls : Fin m → Layer) (j : ℤ) (ξ : Fin m → ℝ) :
    frequency ls j ξ =
      ∑' v, toEnd (fun i => bare (ls i)) j v * phase (argument v ξ) := by
  rw [frequency,plain_coefficient (fun i => shift (ls i) (tilt ξ i))]
  apply tsum_congr
  intro v
  unfold toEnd
  split
  · simp only [walk,shift,bare,mul_one,prod_mul_distrib,phase_product]
  · simp

#print axioms frequency_sum
end
end LongRunVariance.Symbol.Propagation

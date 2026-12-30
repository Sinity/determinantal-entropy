import LongRunVariance.WaveDerivative
import Mathlib.Analysis.Calculus.SmoothSeries

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def harmonics (k : ℤ → ℤ) (a : ℤ → ℂ) : Wave :=
  ∑' j, a j • AddCircle.fourier (k j)

def harmonicTerm (k : ℤ → ℤ) (a : ℤ → ℂ) (j : ℤ) (x : ℝ) :=
  a j * AddCircle.fourier (k j) (x : AddCircle (1:ℝ))

def frequencyMultiplier (j : ℤ) : ℂ := 2*π*Complex.I*j

lemma harmonic_norm (k : ℤ → ℤ) (a : ℤ → ℂ) (j : ℤ) (x : ℝ) :
    ‖harmonicTerm k a j x‖ = ‖a j‖ := by
  rw [harmonicTerm,norm_mul,AddCircle.fourier_apply,Circle.norm_coe,mul_one]

lemma harmonic_sum (k : ℤ → ℤ) {a : ℤ → ℂ} (ha : Summable a) (x : ℝ) :
    HasSum (fun j => harmonicTerm k a j x) (liftWave (harmonics k a) x) := by
  have g : Summable (fun j => (a j • AddCircle.fourier (k j) : Wave)) := by
    apply Summable.of_norm
    simp only [norm_smul,AddCircle.fourier_norm,mul_one]
    exact ha.norm
  exact (ContinuousMap.evalCLM ℂ (x : AddCircle (1:ℝ))).hasSum g.hasSum

theorem harmonic_deriv (k : ℤ → ℤ) {a b : ℤ → ℂ} (ha : Summable a) (hb : Summable b)
    (e : ∀ j, b j = a j * frequencyMultiplier (k j)) : WaveDeriv (harmonics k a) (harmonics k b) := by
  have g (j : ℤ) (y : ℝ) : HasDerivAt (harmonicTerm k a j) (harmonicTerm k b j y) y := by
    have d := (AddCircle.hasDerivAt_fourier (1:ℝ) (k j) y).const_mul (a j)
    simpa only [harmonicTerm,e,frequencyMultiplier,Complex.ofReal_one,div_one,mul_assoc] using! d
  intro x
  have d := hasDerivAt_tsum hb.norm g (fun j y => (harmonic_norm k b j y).le)
    (harmonic_sum k ha 0).summable x
  have t : (fun y => ∑' j, harmonicTerm k a j y) = liftWave (harmonics k a) :=
    funext fun y => (harmonic_sum k ha y).tsum_eq
  rwa [t,(harmonic_sum k hb x).tsum_eq] at d

#print axioms harmonic_deriv
end
end LongRunVariance.Symbol.Propagation

import LongRunVariance.WaveDerivative
import LongRunVariance.CoefficientBudget
import LongRunVariance.EvenCoefficient

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def WaveJet (m : ℕ) (B : ℝ) (f : Wave) :=
  ∃ g : ℕ → Wave, g 0 = f ∧ (∀ i < m, WaveDeriv (g i) (g (i+1))) ∧ ‖g 0‖ ≤ B ∧ ‖g m‖ ≤ B

theorem jet_coeff {m : ℕ} {B : ℝ} {f : Wave} (h : WaveJet m B f) (j : ℤ) :
    (freqSize j)^m * ‖coeff j f‖ ≤ B := by
  obtain ⟨g,rfl,d,b,c⟩ := h
  exact Campaign.UnitCircle.decay_all g d b c j

def productWave {m : ℕ} (A : ℤ → ℝ) (θ u : Fin m → ℝ) :=
  ∏ i, series (fun k => twist (θ i) (onOdd A) k * phase (u i*((k:ℝ)/2)))

def PositiveTarget (c : ℝ) (F : Wave) :=
  ∀ j : ℤ, c/(freqSize (2*j))^48 ≤ (coeff (2*j) F).re

def ProductEstimate (m : ℕ) (A : ℤ → ℝ) (R K : ℝ) (F : Wave) :=
  ∀ θ u : Fin m → ℝ, (∀ i, |θ i| ≤ 1/R) → (∀ i, |u i| ≤ 1/R) →
    ∃ E : Wave, WaveJet 42 (K/R) E ∧ ‖productWave A θ u - (F+E)‖ ≤ K/R^8

theorem integer_of_estimate {m : ℕ} {A : ℤ → ℝ} {R K c : ℝ} {F : Wave}
    (hr : 0 < R) (hc : 0 < c) (pos : PositiveTarget c F)
    (bound : ProductEstimate m A R K F) :
    IntegerStable m A R ((K+K^8/c^7)/R^8) := by
  intro θ u hθ hu j
  obtain ⟨E,h,t⟩ := bound θ u hθ hu
  have g := coeff_trade hr hc _ (pos j) (jet_coeff h _) t
  rw [add_comm (F+E),sub_add_cancel] at g
  exact g

#print axioms jet_coeff
#print axioms integer_of_estimate
end
end LongRunVariance.Symbol.Propagation

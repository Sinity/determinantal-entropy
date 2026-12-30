import LongRunVariance.MeanBound
import LongRunVariance.VarianceProfile

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
open scoped NNReal
variable {m : ℕ} {a : ℤ → ℂ} {B R C N L : ℝ}

/-- The coefficient hypothesis concerns products of individual shifted
symbols, with independent choices of all real and imaginary shifts. -/
def StableAt (m : ℕ) (a : ℤ → ℂ) (R B : ℝ) :=
  ∀ (θ u : Fin m → ℝ), (∀ i, |θ i| ≤ 1/R) → (∀ i, |u i| ≤ 1/R) →
    ∀ j : ℤ, -B ≤ (coeff j (∏ i, series (fun k => twist (θ i) a k * phase (u i*((k:ℝ)/2))))).re

def normalLayer (hn : 0 ≤ N) (strip : Strip a R C) (L : ℝ) (x : Fin m → Arrival)
    (θ : Fin m → ℝ) (h : ∀ i, |θ i| ≤ 1/R) (i : Fin m) : Layer :=
  ⟨twist (θ i) a,fun k => ((x i).weight N L true k:ℂ),(strip _ (h i)).1,(x i).contract hn L true⟩

set_option maxHeartbeats 900000 in
theorem stable_normal (hn : 0 ≤ N) (hc : 0 ≤ C) (hB : 0 ≤ B)
    (strip : Strip a R C) (stable : StableAt m a R B) (L : ℝ) (x : Fin m → Arrival)
    (θ : Fin m → ℝ) (h : ∀ i, |θ i| ≤ 1/R) {b : ℝ} (hb : 0 ≤ b) (j : ℤ) :
    -B - C^m*(m*(2*exp (-b/R+(m*N/L^2)*b^2/2))) ≤
      (propagate (pointMass 0) (List.ofFn (normalLayer hn strip L x θ h)) j).re := by
  refine normal_lower hc (normalLayer hn strip L x θ h) (fun i => (strip _ (h i)).2) j (profile hn L x) ?_
    (profile_total (L := L) hn x) hb hB ?_
  · intro i k
    exact congrArg Complex.ofReal (profile_diag hn L x i k)
  · intro ξ g
    exact stable θ (tilt ξ) h g j

#print axioms stable_normal
end
end LongRunVariance.Symbol.Propagation

import Campaign.Fourier
import LongRunVariance.ShiftBound

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory

def liftWave (f : Wave) (x : ℝ) := f (x : AddCircle (1:ℝ))

def WaveDeriv (f g : Wave) := ∀ x, HasDerivAt (liftWave f) (liftWave g x) x

end
end LongRunVariance.Symbol.Propagation

import LongRunVariance.EndControl
import LongRunVariance.MixedMean
import LongRunVariance.BroadMean

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def pairLoss (A B E F R T : ℝ) :=
  E*B+F+(A*B+1)*(2*exp (-(T/(2*R))+1/2)) +
    (1+A*B*(34*R)^2)*discardC*exp (-(T/(4*R)))

lemma pair_control {A B E F R T : ℝ} (hr : 1 ≤ R) (ht : 16*R ≤ T)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (he : 0 ≤ E) (hf : 0 ≤ F)
    {f g : ℤ → ℂ} (h : EndControl f R T A E) (k : EndControl g R T B F)
    {c d : ℝ} (hc : |c| ≤ 1/T) (hd : |d| ≤ 1/T) (x : ℝ) :
    ‖broadTest f g x (fun i j => c*((i:ℝ)/2)+d*((j:ℝ)/2)) - 1‖ ≤ pairLoss A B E F R T := by
  unfold pairLoss
  apply broad_mean hr ht ha hb h.2.1 k.2.1 h.1 k.1 x (T/(4*R)) _
    (pair_shift (by linarith) hc hd) (by positivity)
  intro u hu
  obtain ⟨sf,bf,cf⟩ := h.2.2 c hc u hu
  obtain ⟨sg,bg,cg⟩ := k.2.2 d hd u hu
  exact mixed_mean ha hb he hf f g (fun i => c*((i:ℝ)/2)) (fun j => d*((j:ℝ)/2))
    x u sf sg bf bg cf cg

#print axioms pair_control
end
end LongRunVariance.Symbol.Propagation

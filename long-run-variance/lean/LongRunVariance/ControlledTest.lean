import LongRunVariance.BroadRate
import LongRunVariance.EmptyTest

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
variable {a : ℤ → ℂ} {R C T N L ε b : ℝ} {m n : ℕ}

def original (hr : 0 < R) (hn : 0 ≤ N) (strip : Strip a R C) (L : ℝ)
    (x : Fin m → Controlled R) := endpoint (fun i => layer hr hn strip L false (x i))

def originalTest (hr : 0 < R) (hn : 0 ≤ N) (strip : Strip a R C) (L : ℝ)
    (x : Fin m → Controlled R) (y : Fin n → Controlled R) (c d w : ℝ) :=
  broadTest (original hr hn strip L x) (original hr hn strip L y) w
    (fun i j => c*((i:ℝ)/2)+d*((j:ℝ)/2))

theorem original_empty (hr : 0 < R) (hn : 0 ≤ N) (strip : Strip a R C) (L : ℝ)
    (x : Fin m → Controlled R) (y : Fin n → Controlled R) (c d w : ℝ) (h : m+n = 0) :
    originalTest hr hn strip L x y c d w = 1 := by
  obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
  rw [originalTest,original,original,empty_endpoint,empty_endpoint]
  apply empty_test
  simp

theorem controlled_test (hr : 1 ≤ R) (ht : 16*R ≤ T) (hn : 0 ≤ N) (hc : 1 ≤ C)
    (he : 0 ≤ ε) (hb : 0 ≤ b) (strip : Strip a R C) (near : NearZero a R ε)
    (hl : 0 < L) (x : Fin m → Controlled R) (y : Fin n → Controlled R)
    {c d : ℝ} (h : |c| ≤ 1/T) (k : |d| ≤ 1/T) (w : ℝ) :
    ‖originalTest (by linarith : 0 < R) hn strip L x y c d w-1‖ ≤ pairPrice m n C ε R b N L T := by
  have tp : 0 < T := by linarith
  have cp : 0 ≤ C := by linarith
  have rp : 0 < R := by linarith
  have f := run_control hr tp hn hc he hb strip near hl x
  have g := run_control hr tp hn hc he hb strip near hl y
  exact broad_run hr ht (by positivity) (by positivity)
    (by unfold runLoss loss; positivity) (by unfold runLoss loss; positivity)
    (by unfold replacementLoss; positivity) (by unfold replacementLoss; positivity) f g h k w

#print axioms original_empty
#print axioms controlled_test
end
end LongRunVariance.Symbol.Propagation

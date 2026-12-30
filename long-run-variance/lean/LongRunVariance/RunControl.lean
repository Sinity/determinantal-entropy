import LongRunVariance.EndControl

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
variable {m : ℕ} {a : ℤ → ℂ} {R C T N L ε b : ℝ}

def RunControl (f : ℤ → ℂ) (R T A E D : ℝ) :=
  TestTail R A f ∧ ∃ g, EndControl g R T A E ∧ TestTail R D (f-g)

def replacementLoss (m : ℕ) (C R N L : ℝ) := 62208*C^m*m*N*R^4/L^3

theorem run_control (hr : 1 ≤ R) (ht : 0 < T) (hn : 0 ≤ N) (hc : 1 ≤ C)
    (he : 0 ≤ ε) (hb : 0 ≤ b) (strip : Strip a R C) (near : NearZero a R ε)
    (hl : 0 < L) (x : Fin m → Controlled R) :
    RunControl (endpoint (fun i => layer (by linarith : 0 < R) hn strip L false (x i))) R T (C^m)
      (runLoss m C ε R b N L) (replacementLoss m C R N L) := by
  have p : 0 < R := by linarith
  have cp : 0 ≤ C := by linarith
  refine ⟨run_tail p cp strip _ (fun i => ⟨(x i).tilt,(x i).bound,rfl⟩),
    _,end_control p ht hn hc he hb strip near L x,?_⟩
  intro j
  have g := quadratic_run hr hn hl cp strip (List.ofFn x) j
  simpa only [List.map_ofFn,List.length_ofFn,Function.comp_def,Pi.sub_apply,endpoint,
    replacementLoss,radius] using! g

#print axioms run_control
end
end LongRunVariance.Symbol.Propagation

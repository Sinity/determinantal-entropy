import LongRunVariance.Retained
import LongRunVariance.EndMean
import LongRunVariance.RunTail

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
variable {m : ℕ} {a : ℤ → ℂ} {R C T N L ε b : ℝ}

def EndControl (f : ℤ → ℂ) (R T A E : ℝ) :=
  Summable f ∧ TestTail R A f ∧
  ∀ c : ℝ, |c| ≤ 1/T → ∀ u ∈ retainedSet (T/(4*R)),
    Summable (fun i => f i*(exp (-u*(c*((i:ℝ)/2))):ℂ)) ∧
    (∀ z, ‖endpointTransform f (fun i => c*((i:ℝ)/2)) u z‖ ≤ A) ∧
    ∀ z, |z| ≤ T/(2*R) → ‖endpointTransform f (fun i => c*((i:ℝ)/2)) u z - 1‖ ≤ E

def runLoss (m : ℕ) (C ε R b N L : ℝ) := loss m C ε R b (m*N/L^2)

theorem end_control (hr : 0 < R) (ht : 0 < T) (hn : 0 ≤ N) (hc : 1 ≤ C)
    (he : 0 ≤ ε) (hb : 0 ≤ b) (strip : Strip a R C) (near : NearZero a R ε)
    (L : ℝ) (x : Fin m → Controlled R) :
    EndControl (endpoint (fun i => layer hr hn strip L true (x i))) R T (C^m)
      (runLoss m C ε R b N L) := by
  let ls := fun i => layer hr hn strip L true (x i)
  have built (i) : Built a R (ls i) := ⟨(x i).tilt,(x i).bound,rfl⟩
  refine ⟨(free_entry ls).summable,run_tail hr (by linarith) strip ls built,?_⟩
  intro c cv u hu
  have v : |u| < T/(4*R) := hu
  have p : |-u*c| ≤ 3/(4*R) := by
    rw [neg_mul,abs_neg]
    exact (scale_shift hr ht cv v.le).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  let y (i) := (x i).toArrival
  have eq (i j) : (ls i).diagonal j = (exp (-(profile hn L y i:ℝ)*((j:ℝ)/2)^2/2):ℂ) :=
    congrArg Complex.ofReal (profile_diag hn L y i j)
  have g (z) := end_mean hr hc he hb strip near ls built (profile hn L y)
    (profile_total hn y) eq c u z p
  exact ⟨tilted_sum hr strip ls built p,fun z => (g z).1,
    fun z hz => (g z).2 (scale_shift hr ht cv hz)⟩

#print axioms end_control
end
end LongRunVariance.Symbol.Propagation

import LongRunVariance.ShiftedFree
import LongRunVariance.FreeUniform

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
open scoped NNReal
variable {m : ℕ} {a : ℤ → ℂ} {R C ε b V : ℝ}

def loss (m : ℕ) (C ε R b V : ℝ) :=
  m*ε*C^m + (C^m+1)*(m*(2*exp (-b/(2*R)+V*b^2/2)))

theorem end_mean (hr : 0 < R) (hc : 1 ≤ C) (he : 0 ≤ ε) (hb : 0 ≤ b)
    (strip : Strip a R C) (near : NearZero a R ε)
    (ls : Fin m → Layer) (built : ∀ i, Built a R (ls i))
    (q : Fin m → ℝ≥0) (v : ∑ i, (q i:ℝ) ≤ V)
    (diag : ∀ i j, (ls i).diagonal j = (exp (-(q i:ℝ)*((j:ℝ)/2)^2/2):ℂ))
    (c u z : ℝ) (hu : |-u*c| ≤ 3/(4*R)) :
    let f := propagate (pointMass 0) (List.ofFn ls)
    let w := endpointTransform f (fun i => c*((i:ℝ)/2)) u z
    ‖w‖ ≤ C^m ∧ (|z*c| ≤ 1/(2*R) → ‖w-1‖ ≤ loss m C ε R b V) := by
  intro f w
  choose θ ht hk using built
  let t (i) := -u*c+θ i
  have g (i) : |t i| ≤ 1/R := (abs_add_le _ _).trans ((add_le_add hu (ht i)).trans_eq (by ring))
  let r (i) : Layer := ⟨twist (t i) a,(ls i).diagonal,(strip _ (g i)).1,(ls i).contract⟩
  let rs (i) := shift (r i) (z*c)
  have rel : List.Forall₂ (SameModulation (-u*c) (z*c)) (List.ofFn ls) (List.ofFn rs) :=
    ofFn_rel _ _ fun i => shift_relation (ls i) (r i) (hk i) rfl rfl
  have e : w = ∑' j, propagate (pointMass 0) (List.ofFn rs) j := endpoint_identity rel
  rw [e]
  have bd (i t') : ‖series (rs i).kernel t'‖ ≤ C :=
    shifted_bound strip (r i) (g i) rfl _ _
  have eq (i j) : (rs i).diagonal j = (exp (-(q i:ℝ)*((j:ℝ)/2)^2/2):ℂ) := diag i j
  refine ⟨free_uniform (by linarith) rs bd q eq,fun hz => ?_⟩
  exact free_close hc he hb rs bd (fun i => shifted_close hr near (r i) (g i) hz rfl) q v eq

#print axioms end_mean
end
end LongRunVariance.Symbol.Propagation

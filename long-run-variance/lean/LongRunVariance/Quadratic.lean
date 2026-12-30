import LongRunVariance.Telescope
import LongRunVariance.Gaussian

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

structure Arrival where
  z : ℝ
  start : ℝ
  tilt : ℝ
  terminal : Bool

def Arrival.weight (x : Arrival) (N L : ℝ) (gaussian : Bool) (i : ℤ) : ℝ :=
  if x.terminal then 1 else if gaussian then gaussianEdge N L x.z x.start ((i:ℝ)/2)
    else residualEdge N L x.z x.start ((i:ℝ)/2)

lemma Arrival.contract (x : Arrival) {N : ℝ} (hn : 0 ≤ N) (L : ℝ) (g : Bool) (i : ℤ) :
    ‖(x.weight N L g i:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,Arrival.weight]
  split
  · simp
  split
  · rw [gaussianEdge,abs_of_pos (exp_pos _),exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hn) (curve_range _).1) (sq_nonneg _)) (by norm_num)
  · rw [abs_of_pos (residual_bounds (L := L) hn x.z x.start ((i:ℝ)/2)).1]
    exact (residual_bounds (L := L) hn x.z x.start ((i:ℝ)/2)).2

structure Controlled (R : ℝ) extends Arrival where
  bound : |tilt| ≤ 1/(4*R)

variable {a : ℤ → ℂ} {R N L C : ℝ}

def layer (hr : 0 < R) (hn : 0 ≤ N) (strip : Strip a R C) (L : ℝ) (g : Bool)
    (x : Controlled R) : Layer :=
  ⟨twist x.tilt a,fun i => (x.weight N L g i:ℂ),
    (strip x.tilt (x.bound.trans (by field_simp <;> norm_num))).1,x.contract hn L g⟩

lemma layer_near (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (strip : Strip a R C)
    (x : Controlled R) :
    Nearby a R (2*N/L^3) (layer hr hn strip L false x) (layer hr hn strip L true x) := by
  refine ⟨⟨x.tilt,x.bound,rfl⟩,rfl,fun i => ?_⟩
  simp only [layer,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Arrival.weight,
    Bool.false_eq_true,ite_false,ite_true]
  split
  · rw [sub_self,abs_zero]; positivity
  · exact (gaussian_error hn hl x.z x.start ((i:ℝ)/2)).trans_eq (by ring)

theorem quadratic_run (hr : 1 ≤ R) (hn : 0 ≤ N) (hl : 0 < L) (hc : 0 ≤ C)
    (strip : Strip a R C) (xs : List (Controlled R)) (j : ℤ) :
    let p := fun g => propagate (pointMass 0)
      (xs.map (layer (by linarith : 0 < R) hn strip L g)) j
    ‖p false - p true‖ ≤
      62208*C^xs.length*xs.length*N*R^4/L^3 * exp (-|(j:ℝ)/2|/(4*R)) := by
  have hp : 0 < R := by linarith
  have rel : List.Forall₂ (Nearby a R (2*N/L^3))
      (xs.map (layer hp hn strip L false)) (xs.map (layer hp hn strip L true)) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons (layer_near hp hn hl strip x) ih
  have e := telescope hr hc (by positivity) strip [] _ _ (by simp) rel j
  simp only [List.nil_append,List.length_nil,zero_add,List.length_map] at e
  exact e.trans_eq (by ring)

#print axioms quadratic_run
end
end LongRunVariance.Symbol.Propagation

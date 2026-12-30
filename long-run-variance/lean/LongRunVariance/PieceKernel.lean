import LongRunVariance.Segment

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {m : ℕ} {R N L C : ℝ} {A : ℤ → ℝ}

def pieceMass (x : Segment R N L m) (A : ℤ → ℝ) (d : ℤ) (v : Fin m → ℤ) :=
  if displacement (oddSteps v) = d then x.term A v else 0

def pieceKernel (x : Segment R N L m) (A : ℤ → ℝ) (d : ℤ) :=
  ∑' v, pieceMass x A d v

theorem piece_entry (hr : 0 < R) (hn : 0 ≤ N) (strip : Strip (onOdd A) R C)
    (x : Segment R N L m) (d : ℤ) :
    HasSum (fun v => (pieceMass x A d v:ℂ)) (original hr hn strip L x.run d) := by
  let ls := fun i => layer hr hn strip L false (x.run i)
  have f : HasSum (toEnd ls d) (original hr hn strip L x.run d) := by
    change HasSum _ (propagate (pointMass 0) (List.ofFn ls) d)
    rw [propagate_eq]
    exact (endpoint_sum ls d).hasSum
  have supp (v) (h : v ∉ Set.range oddSteps) : toEnd ls d v = 0 := by
    have e : walk ls v = 0 := by
      by_contra g
      exact h (interior_support hr hn strip L x.run g)
    simp [toEnd,e]
  refine (oddSteps_inj.hasSum_iff supp |>.mpr f).congr_fun ?_
  intro v
  simp only [pieceMass,Function.comp_apply,toEnd,ls,segment_walk,
    displacement]
  by_cases q : (∑ i, oddSteps v i) = d <;> simp [q]

theorem piece_decay (hr : 0 < R) (hn : 0 ≤ N) (hc : 0 ≤ C) (strip : Strip (onOdd A) R C)
    (x : Segment R N L m) (d : ℤ) :
    Summable (pieceMass x A d) ∧ |pieceKernel x A d| ≤ C^m*exp (-|((d:ℝ)/2)|/(2*R)) := by
  let ls := fun i => layer hr hn strip L false (x.run i)
  have e := piece_entry hr hn strip x d
  have a : ∀ i, Built (onOdd A) R (ls i) :=
    fun i => ⟨(x.run i).tilt,(x.run i).bound,rfl⟩
  have b := strip_entry hr hc strip _ (all_built a) d
  rw [List.length_ofFn] at b
  have g : (pieceKernel x A d:ℂ) = original hr hn strip L x.run d := by
    rw [pieceKernel,Complex.ofReal_tsum,e.tsum_eq]
  have s := Complex.hasSum_re e
  simp only [Complex.ofReal_re] at s
  refine ⟨s.summable,?_⟩
  rw [← Real.norm_eq_abs,← Complex.norm_real,g]
  apply b.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  field_simp
  <;> linarith [abs_nonneg ((d:ℝ)/2)]

#print axioms piece_decay
end
end LongRunVariance.Symbol.Propagation

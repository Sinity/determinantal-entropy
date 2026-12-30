import LongRunVariance.InteriorWalk
import LongRunVariance.InteriorTest
import LongRunVariance.PieceControl

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {m : ℕ} {R N L C : ℝ} {A : ℤ → ℝ}

def siteScore (N L h : ℝ) : Option ℝ → ℝ
  | none => 0
  | some z => edgeScore N L z h

def siteLog (N L h : ℝ) : Option ℝ → ℝ
  | none => 0
  | some z => logEdge N L z h

structure Segment (R N L : ℝ) (m : ℕ) where
  start : ℝ
  data : Fin m → Option ℝ
  bound : ∀ i, |tilt (fun j => siteScore N L start (data j)) i| ≤ 1/(4*R)

def Segment.score (x : Segment R N L m) := fun j => siteScore N L x.start (x.data j)

def Segment.run (x : Segment R N L m) (i : Fin m) : Controlled R :=
  ⟨⟨(x.data i).getD 0,x.start,tilt x.score i,(x.data i).isNone⟩,x.bound i⟩

def Segment.ratioAt (x : Segment R N L m) (v : Fin m → ℤ) (i : Fin m) :=
  exp (siteLog N L (x.start+heightDelta v i) (x.data i) - siteLog N L x.start (x.data i))

def Segment.term (x : Segment R N L m) (A : ℤ → ℝ) (v : Fin m → ℤ) :=
  (∏ i, A (v i)) * ∏ i, x.ratioAt v i

lemma segment_diag (x : Segment R N L m) (v : Fin m → ℤ) (i : Fin m) :
    (x.run i).weight N L false (partialSums (oddSteps v) i) =
      x.ratioAt v i * exp (-(x.score i*heightDelta v i)) := by
  simp only [Segment.run,Arrival.weight,Bool.false_eq_true,ite_false,odd_prefix,
    Segment.score,Segment.ratioAt]
  cases x.data i <;> simp [siteScore,siteLog,residualEdge,← exp_add,sub_eq_add_neg]

theorem segment_walk (hr : 0 < R) (hn : 0 ≤ N) (strip : Strip (onOdd A) R C)
    (x : Segment R N L m) (v : Fin m → ℤ) :
    walk (fun i => layer hr hn strip L false (x.run i)) (oddSteps v) = (x.term A v:ℂ) := by
  have e (i) : onOdd A (oddSteps v i) = (A (v i):ℂ) := odd_eq _ _
  have g (i) : (x.run i).tilt = tilt x.score i := rfl
  simp only [walk,layer,twist,e,g,segment_diag,prod_mul_distrib,← Complex.ofReal_prod,
    ← Complex.ofReal_mul,interior_tilt,← Real.exp_sum,sum_neg_distrib,Segment.term]
  congr 1
  rw [exp_neg]
  field_simp

#print axioms segment_walk
end
end LongRunVariance.Symbol.Propagation

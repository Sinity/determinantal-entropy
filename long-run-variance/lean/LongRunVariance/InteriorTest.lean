import LongRunVariance.OddPair
import LongRunVariance.TestFamily

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
variable {m n : ℕ} {R N C T : ℝ} {A : ℤ → ℝ}

structure Interior (R N L : ℝ) (m : ℕ) where
  start : ℝ
  data : Fin m → ℝ
  bound : ∀ i, |tilt (scores N L start data) i| ≤ 1/(4*R)

variable {L : ℝ}

def Interior.run (x : Interior R N L m) := interior N L x.start x.data x.bound

def Interior.term (x : Interior R N L m) (A : ℤ → ℝ) := interiorTerm A N L x.start x.data

def jumpTest (ht : 1 ≤ T) (r : ℤ) (x : Interior R N L m) (y : Interior R N L n) : Test R T :=
  let hp : 0 < T := by linarith
  let e : |1/T| = 1/T := abs_of_pos (by positivity)
  ⟨m,n,x.run,y.run,-1/T,1/T,by rw [neg_div,abs_neg,e],e.le,(r:ℝ)/2/T⟩

def jumpTerm (A : ℤ → ℝ) (T : ℝ) (r : ℤ) (x : Interior R N L m) (y : Interior R N L n)
    (p : (Fin m → ℤ) × (Fin n → ℤ)) :=
  x.term A p.1 * y.term A p.2 *
    jumpRatio T r (displacement (oddSteps p.1)) (displacement (oddSteps p.2))

theorem interior_test (hr : 0 < R) (hn : 0 ≤ N) (strip : Strip (onOdd A) R C)
    (ht : 1 ≤ T) (r : ℤ) (x : Interior R N L m) (y : Interior R N L n) :
    HasSum (jumpTerm A T r x y) ((jumpTest ht r x y).value hr hn strip L).re := by
  have g := Complex.hasSum_re (odd_pair hr hn strip L x.run y.run ((r:ℝ)/2/T)
    (fun i j => (-1/T)*((i:ℝ)/2)+(1/T)*((j:ℝ)/2)))
  refine g.congr_fun ?_
  intro p
  simp only [Function.comp_apply,pairEmbed,walkPair,Interior.run,interior_walk,
    jumpTerm,Interior.term,jump_ratio ht,← Complex.ofReal_mul,Complex.ofReal_re]

#print axioms interior_test
end
end LongRunVariance.Symbol.Propagation

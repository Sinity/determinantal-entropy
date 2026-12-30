import LongRunVariance.BroadRun

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def unitLoss (P Q H R Z : ℝ) :=
  Q*H*(34*R)^2 + (P*H+(H*H+1)*(2*Z)+(1+H*H*(34*R)^2)*discardC*Z)

lemma budget_bound {A B E F D J P Q H R T Z m n : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (he : 0 ≤ E) (hd : 0 ≤ D) (hj : 0 ≤ J)
    (hp : 0 ≤ P) (hh : 1 ≤ H) (hz : 0 ≤ Z) (hm : 0 ≤ m) (hn : 0 ≤ n) (hl : 1 ≤ m+n)
    (a : A ≤ H) (b : B ≤ H) (e : E ≤ m*P) (f : F ≤ n*P) (d : D ≤ m*Q) (j : J ≤ n*Q)
    (u : exp (-(T/(2*R))+1/2) ≤ Z) (v : exp (-(T/(4*R))) ≤ Z) :
    broadLoss A B E F D J R T ≤ (m+n)*unitLoss P Q H R Z := by
  have h : 0 ≤ H := by linarith
  have c := discardC_nonneg
  have r : D*B+A*J ≤ (m+n)*Q*H := by
    rw [show (m+n)*Q*H = m*Q*H+H*(n*Q) by ring]
    exact add_le_add (mul_le_mul d b hb (hd.trans d)) (mul_le_mul a j hj h)
  have s : E*B+F ≤ (m+n)*(P*H) := by
    rw [show (m+n)*(P*H) = m*P*H+n*P*H by ring]
    exact add_le_add (mul_le_mul e b hb (he.trans e))
      (f.trans (le_mul_of_one_le_right (by positivity) hh))
  have p : (A*B+1)*(2*exp (-(T/(2*R))+1/2)) ≤ (m+n)*((H*H+1)*(2*Z)) := by
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hl)
    gcongr
  have q : (1+A*B*(34*R)^2)*discardC*exp (-(T/(4*R))) ≤
      (m+n)*((1+H*H*(34*R)^2)*discardC*Z) := by
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hl)
    gcongr
  unfold broadLoss pairLoss unitLoss
  exact (add_le_add (mul_le_mul_of_nonneg_right r (sq_nonneg _))
    (add_le_add (add_le_add s p) q)).trans_eq (by ring)

#print axioms budget_bound
end
end LongRunVariance.Symbol.Propagation

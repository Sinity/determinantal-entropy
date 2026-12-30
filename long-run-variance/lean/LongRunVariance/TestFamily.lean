import LongRunVariance.ControlledTest

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset

structure Test (R T : ℝ) where
  m : ℕ
  n : ℕ
  left : Fin m → Controlled R
  right : Fin n → Controlled R
  c : ℝ
  d : ℝ
  hc : |c| ≤ 1/T
  hd : |d| ≤ 1/T
  w : ℝ

variable {a : ℤ → ℂ} {R C T N L D J : ℝ} {t : ℕ}

def Test.size (x : Test R T) := x.m+x.n

def Test.value (x : Test R T) (hr : 0 < R) (hn : 0 ≤ N) (strip : Strip a R C) (L : ℝ) :=
  originalTest hr hn strip L x.left x.right x.c x.d x.w

def FamilyBound (t : ℕ) (T L : ℝ) (hr : 0 < R) (hn : 0 ≤ N) (strip : Strip a R C) :=
  ∀ k : ℕ, ∀ xs : Fin k → Test R T, (∑ i, (xs i).size) ≤ t →
    ∑ i, |((xs i).value hr hn strip L).re-1| ≤ 1/2

theorem test_family (ht : 100 ≤ (t:ℝ)) (hd : 0 ≤ D) (hj : 0 ≤ J)
    (hn : 1 ≤ N) (he : N = log t) (hr : R = 100*N)
    (hT : T = 100000*R*N) (hl : L^2 = t*T^2) (lp : 0 < L)
    (q : 62208*exp (D/t)^t*t*N*R^4/L^3 ≤ (62208000*exp D)/R^8)
    (sm : priceC (exp D) J/R^2 ≤ 1/2)
    (strip : Strip a R (exp (D/t))) (near : NearZero a R (J/((t:ℝ)*R^2))) :
    FamilyBound t T L (by linarith : 0 < R) (by linarith : 0 ≤ N) strip := by
  intro k xs total
  have tp : 0 < (t:ℝ) := by linarith
  have rp : 0 < R := by linarith
  have np : 0 < N := by linarith
  apply family_budget _ (fun i => (xs i).size) tp (by exact_mod_cast total)
  · intro i h
    exact original_empty _ _ _ _ _ _ _ _ _ h
  intro i h
  have len : (xs i).m+(xs i).n ≤ t :=
    (single_le_sum (f := fun j => (xs j).size) (fun j _ => Nat.zero_le _) (mem_univ i)).trans total
  have g : 16*R ≤ T := by rw [hT]; nlinarith
  have u := controlled_test (by linarith : 1 ≤ R) g np.le (one_le_exp_iff.mpr (by positivity))
    (by positivity) (by positivity : 0 ≤ 400*N*R) strip near lp
    (xs i).left (xs i).right (xs i).hc (xs i).hd (xs i).w
  have rate := broad_rate ht (Nat.le_trans (Nat.le_add_right _ _) len)
    (Nat.le_trans (Nat.le_add_left _ _) len) h hd hj hn he hr hT hl lp q sm
  simpa only [Test.value,Test.size,Nat.cast_add] using u.trans rate

#print axioms test_family
end
end LongRunVariance.Symbol.Propagation

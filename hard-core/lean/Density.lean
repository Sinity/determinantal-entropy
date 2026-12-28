import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- The sharp geometric-run envelope and the induction for tail certificates.
   All variables in the envelope are real. No process existence is assumed here. -/
namespace Density

set_option maxHeartbeats 1200000

def cubic (p : ℝ) := 80*p^3 - 56*p^2 + 7*p + 1
def gap11 (r p w : ℝ) :=
  1 - 2*r + 3*r^2 - 4*r^3 + 5*r^4 - p*(6-12*r+12*r^2)
  + p^2*(6-4*r) - w*(4-6*r-2*p)

noncomputable def lin (p : ℝ) := -5/4 + 15/2*p - 12*p^2 + 2*p^3
noncomputable def quad (p : ℝ) := -1/2 + 11/2*p - 10*p^2

theorem rootSigns : 0 < cubic 0.35775 ∧ cubic 0.35776 < 0 := by
  norm_num [cubic]

theorem cubicDrop {s p : ℝ} (hs : 0.35775 ≤ s) (h : s ≤ p) (hp : p ≤ 3/8) :
    cubic p ≤ cubic s - (p-s)/2 := by
  have t : 80*(p^2+p*s+s^2) - 56*(p+s) + 7 ≤ -(1/2 : ℝ) := by
    nlinarith only [hs,h,mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ p by linarith),
      mul_nonneg (sub_nonneg.mpr (h.trans hp)) (show 0 ≤ s by linarith),
      sq_nonneg (p-s)]
  unfold cubic
  nlinarith only [mul_le_mul_of_nonneg_left t (sub_nonneg.mpr h)]

theorem remainder {p x : ℝ} (lo : 0.35775 ≤ p) (hi : p ≤ 3/8)
    (hx : 0 ≤ x) (bx : x ≤ 1/25) :
    lin p + quad p*x + (10*p-2)*x^2 + (1+3*p)*x^3 - 4*x^4 ≤ -1/2500 := by
  have hl : lin p ≤ -0.011 := by
    have q : 15/2-12*(p+0.35775)+2*(p^2+p*0.35775+0.35775^2) ≤ 0 := by
      nlinarith only [lo, mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ p by linarith)]
    unfold lin
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lo) q]
  have hq : quad p ≤ 0.19 := by
    unfold quad
    nlinarith only [lo,sq_nonneg (p-0.35775)]
  have bx2 : x^2 ≤ (1/25 : ℝ)^2 := by nlinarith
  have bx3 : x^3 ≤ (1/25 : ℝ)^3 := by
    nlinarith only [bx,mul_le_mul_of_nonneg_right bx2 hx]
  nlinarith only [hl, mul_le_mul_of_nonneg_right hq hx, bx, bx2, bx3,
    mul_le_mul_of_nonneg_right hi (sq_nonneg x),
    mul_le_mul_of_nonneg_right hi (pow_nonneg hx 3), pow_nonneg hx 4]

/-- Geometric runs q₁ = a, q₂ = a*r. The first three inequalities are the
variance and ordinary gaps 5 and 7. The last four are the sandwich tests
after cancellation of the strictly positive factors (v = pc). -/
theorem sharp {s p a r v : ℝ}
    (hs : 0.35775 ≤ s) (root : cubic s = 0) (hp : s ≤ p)
    (var : 0 ≤ 1+2*a-5*p) (g5 : 0 ≤ 1-2*a)
    (g7 : 0 ≤ 1-2*a-2*p+a^2+2*a*r)
    (f5 : 0 ≤ 1-2*r) (f6 : 0 ≤ r^3+v*(1-2*r-p))
    (f7 : 0 ≤ 1-2*r-2*p+3*r^2)
    (f11 : 0 ≤ gap11 r p (r*(p-v))) :
    p = s ∧ r = 1/2 ∧ 8*p*v = 1 := by
  have lo := hs.trans hp
  have ha : 0.39 ≤ a := by linarith only [lo,var]
  have hb : 1/6 < a*r := by
    nlinarith only [ha,g5,g7,lo,mul_nonneg (sub_nonneg.mpr ha) g5]
  have hr : 1/3 < r := by
    apply lt_of_not_ge
    intro he
    have ha0 : 0 ≤ a := by linarith only [ha]
    linarith only [hb,g5,mul_le_mul_of_nonneg_left he ha0]
  have lr : 0.46 < r := by
    apply lt_of_not_ge
    intro h
    nlinarith only [hr,h,lo,f7,mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr h)]
  have hi : p ≤ 3/8 := by nlinarith only [hr,f5,f7,mul_nonneg (sub_nonneg.mpr hr.le) f5]
  have hbpos : 0 < 2*r+p-1 := by linarith only [lr,lo]
  have hc : 0 < r*(4-6*r-2*p) := by
    exact mul_pos (by linarith only [lr]) (by linarith only [hi,f5])
  let x := 1/2-r
  have hx : 0 ≤ x := by unfold x; linarith only [f5]
  have bx : x ≤ 1/25 := by unfold x; linarith only [lr]
  have rem := mul_le_mul_of_nonneg_left (remainder lo hi hx bx) hx
  have key : (2*r+p-1)*gap11 r p (r*(p-v)) + r*(4-6*r-2*p)*(r^3+v*(1-2*r-p))
      = cubic p/16 + x*(lin p + quad p*x + (10*p-2)*x^2 + (1+3*p)*x^3 - 4*x^4) := by
    unfold x gap11 cubic lin quad
    ring
  have prod := mul_nonneg hbpos.le f11
  have prod' := mul_nonneg hc.le f6
  have drop := cubicDrop hs hp hi
  have eqp : p = s := by linarith only [drop,root,hp,rem,hx,key,prod,prod']
  have eqr : r = 1/2 := by
    have : x = 0 := by linarith only [drop,root,hp,rem,hx,key,prod,prod']
    unfold x at this
    linarith only [this]
  have zero : r^3+v*(1-2*r-p) = 0 := by
    by_contra h
    have t := mul_pos hc (lt_of_le_of_ne f6 (Ne.symm h))
    linarith only [drop,root,hp,rem,hx,key,prod,t]
  rw [eqr] at zero
  exact ⟨eqp,eqr,by nlinarith only [zero]⟩

/-- A prefix, a cone at the cutoff, and a block test give the entire tail. -/
theorem block {m d : ℕ} (hd : 0 < d) (P C : ℕ → Prop)
    (prefixOK : ∀ i, i < m → P i) (entry : C m)
    (step : ∀ n, m ≤ n → C n → C (n+d) ∧ ∀ j, j < d → P (n+j)) :
    ∀ i, P i := by
  have starts (t : ℕ) : C (m+t*d) := by
    induction t with
    | zero => simpa using entry
    | succ t ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact (step _ (Nat.le_add_right _ _) ih).1
  intro i
  by_cases h : i < m
  · exact prefixOK _ h
  have out := (step _ (Nat.le_add_right _ _) (starts ((i-m)/d))).2 _ (Nat.mod_lt (i-m) hd)
  rw [Nat.add_assoc, Nat.mul_comm ((i-m)/d), Nat.div_add_mod, Nat.add_sub_of_le (Nat.le_of_not_gt h)] at out
  exact out

/-- For D(z) f(z) = rz² + (v-r)z³ + w z⁵ with w = r(p-v),
    the four observable sandwich tests force the same conclusion. -/
theorem sharpOfRecurrence {s p a r v : ℝ} (f : ℕ → ℝ)
    (hs : 0.35775 ≤ s) (root : cubic s = 0) (hp : s ≤ p)
    (var : 0 ≤ 1+2*a-5*p) (g5 : 0 ≤ 1-2*a)
    (g7 : 0 ≤ 1-2*a-2*p+a^2+2*a*r) (hv : 0 < v)
    (f0 : f 0 = 0) (f1 : f 1 = 0) (f2 : f 2 = r)
    (f3 : f 3 = f 2-r*f 1+(r-p)*f 0+(v-r))
    (f4 : f 4 = f 3-r*f 2+(r-p)*f 1)
    (f5 : f 5 = f 4-r*f 3+(r-p)*f 2-r*(p-v)*f 0+r*(p-v))
    (hrec : ∀ i : ℕ, 1 ≤ i →
      f (i+5) = f (i+4)-r*f (i+3)+(r-p)*f (i+2)-r*(p-v)*f i)
    (nonneg : ∀ i, 0 ≤ f i) :
    p = s ∧ r = 1/2 ∧ 8*p*v = 1 := by
  have t3 : f 3 = v := by rw [f3,f2,f1,f0]; ring
  have t4 : f 4 = v-r^2 := by rw [f4,t3,f2,f1]; ring
  have t5 : f 5 = v*(1-2*r) := by rw [f5,t4,t3,f2,f0]; ring
  have t6 : f 6 = r^3+v*(1-2*r-p) := by
    rw [show f 6 = f 5-r*f 4+(r-p)*f 3-r*(p-v)*f 1 from hrec 1 (by decide), t5,t4,t3,f1]
    ring
  have t7 : f 7 = v*(1-2*r-2*p+3*r^2) := by
    rw [show f 7 = f 6-r*f 5+(r-p)*f 4-r*(p-v)*f 2 from hrec 2 (by decide), t6,t5,t4,f2]
    ring
  have t11 : f 11 = v*gap11 r p (r*(p-v)) := by
    rw [show f 11 = f 10-r*f 9+(r-p)*f 8-r*(p-v)*f 6 from hrec 6 (by decide),
        show f 10 = f 9-r*f 8+(r-p)*f 7-r*(p-v)*f 5 from hrec 5 (by decide),
        show f 9 = f 8-r*f 7+(r-p)*f 6-r*(p-v)*f 4 from hrec 4 (by decide),
        show f 8 = f 7-r*f 6+(r-p)*f 5-r*(p-v)*f 3 from hrec 3 (by decide),
        t7,t6,t5,t4,t3]
    unfold gap11
    ring
  have cancel {i : ℕ} {u : ℝ} (eq : f i = v*u) : 0 ≤ u := by
    have h := nonneg i
    rw [eq] at h
    exact nonneg_of_mul_nonneg_right h hv
  exact sharp hs root hp var g5 g7 (cancel t5) (by rw [← t6]; exact nonneg 6) (cancel t7) (cancel t11)

#print axioms sharpOfRecurrence

#print axioms rootSigns
#print axioms cubicDrop
#print axioms remainder
#print axioms sharp
#print axioms block
end Density

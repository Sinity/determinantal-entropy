import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Algebra of the two-dependent renewal optimum. No stochastic assumptions
are implicit. The variance inequality and first-return recurrence are inputs. -/
namespace Renewal

noncomputable def P (a : ℝ) := (1 - 2*a + 3*a^2)/2
def Q (a : ℝ) := 1 - 4*a + 4*a^2 + 4*a^3 - 9*a^4
def Root (a : ℝ) : Prop := (45432/100000) < a ∧ a < (45434/100000) ∧ Q a = 0

theorem exists_root : ∃ a, Root a := by
  have hc : Continuous Q := by unfold Q; fun_prop
  have lo : 0 < Q (45432/100000) := by norm_num [Q]
  have hi : Q (45434/100000) < 0 := by norm_num [Q]
  obtain ⟨a, ⟨l,u⟩, h⟩ := intermediate_value_Icc' (by norm_num : ((45432/100000):ℝ) ≤ (45434/100000))
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (Q (45434/100000)) (Q (45432/100000)) from ⟨hi.le, lo.le⟩)
  exact ⟨a, l.lt_of_ne (by rintro rfl; exact lo.ne h.symm),
    u.lt_of_ne (by rintro rfl; exact hi.ne h), h⟩

def Necessary (x p : ℝ) : Prop :=
  0 ≤ 1 + 2*x - 5*p ∧ 0 ≤ p*(1-2*x) ∧
  0 ≤ p*(1-2*x)-p^2+x^3 ∧ 0 ≤ p*(1-2*x-2*p+3*x^2)

lemma bounds {a : ℝ} (r : Root a) : (355/1000) < P a ∧ P a < (356/1000) := by
  obtain ⟨l,u,_⟩ := r
  unfold P
  constructor
  · nlinarith [sq_nonneg (a-(45432/100000))]
  · nlinarith [mul_pos (sub_pos.mpr l) (sub_pos.mpr u)]

lemma active {a : ℝ} (r : Root a) : P a*(1-2*a)-(P a)^2+a^3 = 0 := by
  have h := r.2.2
  unfold P
  unfold Q at h
  linear_combination h/4

lemma feasible {a : ℝ} (r : Root a) : Necessary a (P a) := by
  obtain ⟨l,u⟩ := bounds r
  refine ⟨by linarith [r.1], mul_nonneg (by linarith) (by linarith [r.2.1]),
    (active r).ge, ?_⟩
  unfold P
  exact le_of_eq (by ring)

theorem rigidity {a x p : ℝ} (r : Root a) (c : Necessary x p)
    (hp : P a ≤ p) : x = a ∧ p = P a := by
  obtain ⟨v,f,g,h⟩ := c
  have l := (bounds r).1
  have ap := r.1
  have au := r.2.1
  have pos : 0 < p := by linarith
  have xl : 1/3 < x := by linarith
  have xu : x ≤ 1/2 := by nlinarith
  have xp : p ≤ P x := by
    have := nonneg_of_mul_nonneg_right h pos
    unfold P
    linarith
  rcases lt_trichotomy x a with hx | hx | hx
  · have : P x < P a := by
      unfold P
      nlinarith [mul_pos (sub_pos.mpr hx) (show 0 < 3*(a+x)-2 by linarith)]
    linarith
  · subst x
    exact ⟨rfl, le_antisymm xp hp⟩
  · have s : x^2+x*a+a^2 < 2*P a := by
      nlinarith [mul_nonneg (sub_nonneg.mpr xu) (show 0 ≤ x+1/2 by linarith),
        mul_nonneg (sub_nonneg.mpr xu) (show 0 ≤ a by linarith),
        mul_nonneg (sub_nonneg.mpr au.le) (show 0 ≤ a+(45434/100000) by linarith)]
    have t := mul_pos (sub_pos.mpr hx) (sub_pos.mpr s)
    have w := mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ p+P a+2*x-1 by linarith)
    nlinarith only [active r, t, w, g]

theorem sharp {a x p : ℝ} (r : Root a) (c : Necessary x p) :
    p ≤ P a ∧ (p = P a → x = a) := by
  refine ⟨le_of_not_gt fun h => h.ne (rigidity r c h.le).2.symm,
    fun h => (rigidity r c h.ge).1⟩

theorem unique_root {a x : ℝ} (r : Root a) (s : Root x) : x = a :=
  (rigidity r (feasible s) (sharp s (feasible r)).1).1

/-- First-return coefficients. Gap zero is unused. -/
def gap (a p : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => a
  | 3 => p
  | n+4 => gap a p (n+3) - a * gap a p (n+2) + (a-p) * gap a p (n+1)

lemma step (a p : ℝ) (n : ℕ) :
    gap a p (n+4) = gap a p (n+3) - a * gap a p (n+2) + (a-p) * gap a p (n+1) :=
  by rw [gap]

def H4 (a p : ℝ) := 1-a-2*p+a^2
def H5 (a p : ℝ) := H4 a p - p*(1-2*a)

/-- Multiply the original recurrence by the degree-four truncation
of the reciprocal denominator. The lag-six term vanishes by f₆ = 0. -/
theorem jump {a p : ℝ} (e : p*(1-2*a)-p^2+a^3 = 0) (n : ℕ) :
    gap a p (n+8) = H5 a p * gap a p (n+3) + (a-p)*H4 a p * gap a p (n+1) := by
  unfold H5 H4
  linear_combination step a p (n+4) + step a p (n+3) + (1-a) * step a p (n+2)
    + (1-a-p) * step a p (n+1) + (1-a-2*p+a^2) * step a p n - gap a p (n+2) * e

lemma initial {a : ℝ} (r : Root a) :
    0 < gap a (P a) 2 ∧ 0 < gap a (P a) 3 ∧ 0 < gap a (P a) 4 ∧
    0 < gap a (P a) 5 ∧ gap a (P a) 6 = 0 ∧ gap a (P a) 7 = 0 := by
  have l := (bounds r).1
  have al := r.1
  have au := r.2.1
  simp only [gap]
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos (sub_pos.mpr au) (show 0 < a+(45434/100000) by linarith)]
  · nlinarith [mul_pos (show 0 < P a by linarith) (show 0 < 1-2*a by linarith)]
  · linear_combination active r
  · unfold P
    ring

theorem support {a : ℝ} (r : Root a) (n : ℕ) (hn : 2 ≤ n) :
    if n = 6 ∨ n = 7 then gap a (P a) n = 0 else 0 < gap a (P a) n := by
  obtain ⟨h2,h3,h4,h5,h6,h7⟩ := initial r
  obtain ⟨l,u⟩ := bounds r
  have al := r.1
  have au := r.2.1
  have w : 0 < (a-P a)*H4 a (P a) := by
    apply mul_pos (by linarith)
    unfold H4
    nlinarith [sq_nonneg (a-(45/100))]
  have v : 0 < H5 a (P a) := by
    unfold H5 H4
    nlinarith [sq_nonneg (a-(45/100)),
      mul_pos (sub_pos.mpr al) (sub_pos.mpr l)]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < 8
    · interval_cases n <;> norm_num <;> assumption
    obtain ⟨k,rfl⟩ : ∃ k, n = k+8 := ⟨n-8, by omega⟩
    rw [ite_eq_right (by omega), jump (active r)]
    have first := ih (k+3) (by omega) (by omega)
    split at first
    · rw [first, mul_zero, zero_add]
      apply mul_pos w
      have second := ih (k+1) (by omega) (by omega)
      rw [ite_eq_right (by omega)] at second
      exact second
    · apply add_pos_of_pos_of_nonneg (mul_pos v first)
      apply mul_nonneg w.le
      by_cases hk : k = 0
      · subst k
        simp [gap]
      have second := ih (k+1) (by omega) (by omega)
      split at second
      · exact second.ge
      · exact second.le

/-- A purely algebraic feasible pair. -/
def Allowed (x p : ℝ) : Prop :=
  0 ≤ 1 + 2*x - 5*p ∧ ∀ n : ℕ, 2 ≤ n → 0 ≤ gap x p n

lemma necessary_of_allowed {x p : ℝ} (h : Allowed x p) : Necessary x p := by
  obtain ⟨v,f⟩ := h
  have h5 := f 5 (by decide)
  have h6 := f 6 (by decide)
  have h7 := f 7 (by decide)
  simp only [gap] at h5 h6 h7
  exact ⟨v, by linear_combination h5, by linear_combination h6, by linear_combination h7⟩

theorem optimum : ∃ a, Root a ∧ Allowed a (P a) ∧
    ∀ x p, Allowed x p → p ≤ P a ∧ (p = P a → x = a) := by
  obtain ⟨a,r⟩ := exists_root
  refine ⟨a,r,⟨(feasible r).1, ?_⟩,fun _ _ h => sharp r (necessary_of_allowed h)⟩
  intro n hn
  have h := support r n hn
  split at h
  · exact h.ge
  · exact h.le

#check jump
#print axioms jump
#check optimum
#print axioms optimum
#check sharp
#check support
#print axioms exists_root
#print axioms sharp
#print axioms feasible
#print axioms unique_root
#print axioms support
end Renewal

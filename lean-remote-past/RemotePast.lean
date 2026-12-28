-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! The finite width bound of Theorem 1 of "The remote past of a stationary
determinantal process". Histories are newest first, future words oldest first.
Apply the one-sided estimate twice, counting the forced symbol as true each time.
All logarithms are natural. -/
noncomputable section
namespace RemotePast
open Real Filter Finset
open scoped Topology

theorem pinsker {p q : ℝ} (hq : 0 < q) (hle : q ≤ p) (hp : p < 1) :
    2 * (p-q)^2 ≤ p * (log p - log q) + (1-p) * (log (1-p) - log (1-q)) := by
  let f := fun x : ℝ => p * (log p - log x) +
    (1-p) * (log (1-p) - log (1-x)) - 2 * (p-x)^2
  have hd : ∀ x ∈ Set.Icc q p, HasDerivAt f
      ((x-p) * (1-2*x)^2 / (x*(1-x))) x := by
    intro x hx
    have xp := lt_of_lt_of_le hq hx.1
    have xm := sub_pos.mpr (lt_of_le_of_lt hx.2 hp)
    have h := (((((hasDerivAt_id' x).log xp.ne').const_sub (log p)).const_mul p).add
      (((((hasDerivAt_id' x).const_sub 1).log xm.ne').const_sub
        (log (1-p))).const_mul (1-p))).sub
      ((((hasDerivAt_id' x).const_sub p).pow 2).const_mul 2)
    convert h using 1
    field_simp
    ring
  have ha : AntitoneOn f (Set.Icc q p) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc q p)
      (f' := fun x => (x-p) * (1-2*x)^2 / (x*(1-x)))
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have h : x ∈ Set.Icc q p := interior_subset hx
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.2) (sq_nonneg _))
        (mul_nonneg (hq.le.trans h.1) (sub_nonneg.mpr (h.2.trans hp.le)))
  have h := ha (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
  simpa [f, sub_nonneg] using h

abbrev Forecast := List Bool → ℝ

def Valid (P : Forecast) := ∀ s, 0 < P s ∧ P s < 1

def mass (P : Forecast) (s : List Bool) : List Bool → ℝ
  | [] => 1
  | true :: w => P s * mass P (true :: s) w
  | false :: w => (1-P s) * mass P (false :: s) w

def mean (P g : Forecast) (s : List Bool) : ℕ → ℝ
  | 0 => g s
  | j+1 => P s * mean P g (true :: s) j + (1-P s) * mean P g (false :: s) j

def total (P Q : Forecast) (s : List Bool) (n : ℕ) :=
  ∑ j ∈ range n, mean P (P-Q) s j

lemma total_succ (P Q : Forecast) (s : List Bool) (n : ℕ) :
    total P Q s (n+1) = P s - Q s +
      (P s * total P Q (true :: s) n + (1-P s) * total P Q (false :: s) n) := by
  unfold total
  rw [sum_range_succ', mul_sum, mul_sum, ← sum_add_distrib, add_comm]
  simp only [mean, Pi.sub_apply]

lemma positive {P : Forecast} (h : Valid P) (s w : List Bool) : 0 < mass P s w := by
  induction w generalizing s with
  | nil => exact zero_lt_one
  | cons b w ih =>
    cases b
    · exact mul_pos (sub_pos.mpr (h s).2) (ih _)
    · exact mul_pos (h s).1 (ih _)

/-- Propagate a supporting line to 2x² through the entire tree. The budget C
bounds the log likelihood ratio at the leaves, with no expectation assumed. -/
theorem budget {P Q : Forecast} (hp : Valid P) (hq : Valid Q)
    (hl : ∀ s, Q s ≤ P s) (d : ℝ) (n : ℕ) (s : List Bool) (C : ℝ)
    (bound : ∀ w : List Bool, w.length = n → log (mass P s w) - log (mass Q s w) ≤ C) :
    4*d*total P Q s n - 2*(n : ℝ)*d^2 ≤ C := by
  induction n generalizing s C with
  | zero => simpa [total, mass] using bound [] rfl
  | succ n ih =>
    have ht := ih (true :: s) (C - (log (P s) - log (Q s))) (by
      intro w hw
      have h := bound (true :: w) (by simp [hw])
      rw [mass, mass, log_mul (hp s).1.ne' (positive hp _ _).ne',
        log_mul (hq s).1.ne' (positive hq _ _).ne'] at h
      linarith)
    have hf := ih (false :: s) (C - (log (1-P s) - log (1-Q s))) (by
      intro w hw
      have h := bound (false :: w) (by simp [hw])
      rw [mass, mass, log_mul (sub_pos.mpr (hp s).2).ne' (positive hp _ _).ne',
        log_mul (sub_pos.mpr (hq s).2).ne' (positive hq _ _).ne'] at h
      linarith)
    rw [total_succ, Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left ht (hp s).1.le,
      mul_le_mul_of_nonneg_left hf (sub_pos.mpr (hp s).2).le,
      pinsker (hq s).1 (hl s) (hp s).2, sq_nonneg (P s - Q s - d)]

/-- Each k selects ONE exterior for all histories. The lower bound concerns
only histories made entirely of the forced symbol. The cross product is
the regression comparison after Bayes cancellation. -/
structure Side where
  P : Forecast
  Q : ℕ → Forecast
  L : Forecast
  a : ℝ
  pos : 0 < a
  ordinary : Valid P
  forced : ∀ k, Valid (Q k)
  decreases : ∀ k s, Q k s ≤ P s
  floor : ∀ k j, a ≤ Q k (List.replicate j true)
  regression : ∀ k w, mass P [] w * mass (Q k) [] (List.replicate w.length true) ≤
    mass P [] (List.replicate w.length true) * mass (Q k) [] w
  exhaustion : ∀ s, Tendsto (fun k => Q k s) atTop (𝓝 (L s))

namespace Side
variable (S : Side)

def gap (j : ℕ) := mean S.P (S.P-S.L) [] j

def radius (n : ℕ) :=
  √(log (mass S.P [] (List.replicate n true) / S.a^n) / (2*(n : ℝ)))

lemma run (k n j : ℕ) :
    S.a^n ≤ mass (S.Q k) (List.replicate j true) (List.replicate n true) := by
  induction n generalizing j with
  | zero => simp [mass]
  | succ n ih =>
    rw [pow_succ', List.replicate_succ, mass]
    exact mul_le_mul (S.floor k j) (ih (j+1)) (pow_nonneg S.pos.le _) (S.forced k _).1.le

theorem likelihood (k n : ℕ) (w : List Bool) (hw : w.length = n) :
    log (mass S.P [] w) - log (mass (S.Q k) [] w) ≤
      log (mass S.P [] (List.replicate n true) / S.a^n) := by
  have hp := positive S.ordinary [] w
  have hq := positive (S.forced k) [] w
  rw [← log_div hp.ne' hq.ne']
  apply Real.log_le_log (div_pos hp hq)
  rw [div_le_div_iff₀ hq (pow_pos S.pos n)]
  have h := S.regression k w
  rw [hw] at h
  exact (mul_le_mul_of_nonneg_left (S.run k n 0) hp.le).trans h

lemma convergence (n : ℕ) (s : List Bool) :
    Tendsto (fun k => mean S.P (S.P-S.Q k) s n) atTop (𝓝 (mean S.P (S.P-S.L) s n)) := by
  induction n generalizing s with
  | zero =>
    simp only [mean, Pi.sub_apply]
    exact tendsto_const_nhds.sub (S.exhaustion s)
  | succ n ih =>
    simp only [mean]
    exact (tendsto_const_nhds.mul (ih (true :: s))).add
      (tendsto_const_nhds.mul (ih (false :: s)))

theorem average (n : ℕ) (hn : 0 < n) :
    (∑ j ∈ range n, S.gap j) / n ≤ S.radius n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let d := total S.P S.L [] n / n
  have hlim : Tendsto (fun k => total S.P (S.Q k) [] n) atTop
      (𝓝 (total S.P S.L [] n)) := by
    unfold total
    exact tendsto_finsetSum _ fun i _ => S.convergence i []
  have h := le_of_tendsto' (((tendsto_const_nhds (x := 4*d)).mul hlim).sub
    (tendsto_const_nhds (x := 2*(n : ℝ)*d^2))) fun k =>
      budget S.ordinary (S.forced k) (S.decreases k) d n [] _ (S.likelihood k n)
  change d ≤ S.radius n
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (by positivity : 0 < 2*(n : ℝ))]
  have he : total S.P S.L [] n = d*n := (div_mul_cancel₀ _ hn'.ne').symm
  rw [he] at h
  linarith only [h]

end Side

/-- In the application A predicts ones, B predicts zeros after complementing.
The sum of their gaps is E[U_j-L_j]. Nesting is needed only in mean. -/
theorem width (A B : Side) (nested : Antitone fun j => A.gap j + B.gap j)
    (n : ℕ) (hn : 0 < n) :
    A.gap (n-1) + B.gap (n-1) ≤ A.radius n + B.radius n := by
  refine le_trans ?_ (add_le_add (A.average n hn) (B.average n hn))
  rw [← add_div, ← sum_add_distrib, le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))]
  have h := sum_le_sum (s := range n) fun i hi =>
    nested (show i ≤ n-1 from Nat.le_sub_one_of_lt (mem_range.mp hi))
  simpa only [sum_const, card_range, nsmul_eq_mul, mul_comm] using h
lemma Side.log_run (S : Side) (n j : ℕ) :
    log (mass S.P (List.replicate j true) (List.replicate n true)) =
      ∑ i ∈ range n, log (S.P (List.replicate (j+i) true)) := by
  induction n generalizing j with
  | zero => simp [mass]
  | succ n ih =>
    rw [List.replicate_succ, mass, log_mul (S.ordinary _).1.ne'
      (positive S.ordinary _ _).ne', sum_range_succ', add_comm, ← List.replicate_succ, ih]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

/-- The all-true one-step limit is the only further asymptotic input. -/
theorem Side.vanish (S : Side)
    (h : Tendsto (fun j => S.P (List.replicate j true)) atTop (𝓝 S.a)) :
    Tendsto S.radius atTop (𝓝 0) := by
  have hc := (h.log S.pos.ne').cesaro
  have hl := ((hc.sub (tendsto_const_nhds (x := log S.a))).div_const 2).sqrt
  rw [sub_self, zero_div, Real.sqrt_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht := S.log_run n 0
  simp only [List.replicate_zero, Nat.zero_add] at ht
  unfold Side.radius
  rw [log_div (positive S.ordinary _ _).ne' (pow_pos S.pos n).ne', ht, log_pow]
  congr 1
  field_simp

theorem Side.nonneg (S : Side) (n : ℕ) : 0 ≤ S.gap n := by
  suffices ∀ s, 0 ≤ mean S.P (S.P-S.L) s n from this []
  induction n with
  | zero =>
    intro s
    exact sub_nonneg.mpr (le_of_tendsto' (S.exhaustion s) (fun k => S.decreases k s))
  | succ n ih =>
    intro s
    exact add_nonneg (mul_nonneg (S.ordinary s).1.le (ih _))
      (mul_nonneg (sub_pos.mpr (S.ordinary s).2).le (ih _))

theorem forgetting (A B : Side) (nested : Antitone fun j => A.gap j + B.gap j)
    (ha : Tendsto (fun j => A.P (List.replicate j true)) atTop (𝓝 A.a))
    (hb : Tendsto (fun j => B.P (List.replicate j true)) atTop (𝓝 B.a)) :
    Tendsto (fun j => A.gap j + B.gap j) atTop (𝓝 0) := by
  have h := ((A.vanish ha).add (B.vanish hb)).comp (tendsto_add_atTop_nat 1)
  rw [zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun j => add_nonneg (A.nonneg j) (B.nonneg j))
    (fun j => width A B nested (j+1) (Nat.succ_pos j))

def fair : Side where
  P := fun _ => 1/2
  Q := fun _ _ => 1/2
  L := fun _ => 1/2
  a := 1/2
  pos := by norm_num
  ordinary := by intro s; norm_num
  forced := by intro k s; norm_num
  decreases := fun _ _ => le_rfl
  floor := fun _ _ => le_rfl
  regression := by intro k w; exact (mul_comm _ _).le
  exhaustion := fun _ => tendsto_const_nhds

theorem sharp_at_one : fair.gap 0 + fair.gap 0 = fair.radius 1 + fair.radius 1 := by
  norm_num [Side.gap, Side.radius, mean, fair, mass, List.replicate_succ]

end RemotePast

import Entropy.Slater
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! Exponential moments of Lipschitz functions under a created state. -/
noncomputable section
namespace Entropy
open Finset MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

/-- Two-point case of Hoeffding's lemma. -/
lemma two_point {p q a b L : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1)
    (hab : |a - b| ≤ 2 * L) (t : ℝ) :
    p * Real.exp (t * a) + q * Real.exp (t * b) ≤
      Real.exp (t * (p * a + q * b) + t ^ 2 * L ^ 2 / 2) := by
  have hL : 0 ≤ L := by linarith [abs_nonneg (a - b)]
  let f : Bool → ENNReal := fun x => ENNReal.ofReal (if x then p else q)
  have hf : ∑ x, f x = 1 := by
    simp only [Fintype.sum_bool, f, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp hq, h, ENNReal.ofReal_one]
  let P : PMF Bool := PMF.ofFintype f hf
  have I (g : Bool → ℝ) : ∫ x, g x ∂P.toMeasure = p * g true + q * g false := by
    rw [PMF.integral_eq_sum]
    simp [P, f, PMF.ofFintype_apply, ENNReal.toReal_ofReal, hp, hq]
  let X : Bool → ℝ := fun x => if x then a else b
  have hX := hasSubgaussianMGF_of_mem_Icc (μ := P.toMeasure) (X := X) (a := min a b)
    (b := min a b + 2 * L) (measurable_of_finite X).aemeasurable (.of_forall fun x => by
      have := abs_le.mp hab
      cases x <;> rcases le_total a b with l | l <;> simp [X, l] <;> linarith)
  have m := hX.mgf_le t
  have c : (((‖min a b + 2 * L - min a b‖₊ / 2) ^ 2 : NNReal) : ℝ) = L ^ 2 := by
    push_cast
    rw [add_sub_cancel_left, Real.norm_of_nonneg (by linarith)]; ring
  rw [c, mgf, I, I] at m
  simp only [X, ↓reduceIte, Bool.false_eq_true] at m
  have e : p * Real.exp (t * a) + q * Real.exp (t * b) =
      Real.exp (t * (p * a + q * b)) * (p * Real.exp (t * (a - (p * a + q * b))) +
        q * Real.exp (t * (b - (p * a + q * b)))) := by
    rw [mul_add, mul_left_comm, mul_left_comm _ q, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [e, Real.exp_add]
  refine mul_le_mul_of_nonneg_left (m.trans (le_of_eq ?_)) (Real.exp_pos _).le
  ring_nf

variable {n : ℕ}

def cons (b : Bool) (g : (Fin (n+1) → Bool) → ℝ) (y : Fin n → Bool) : ℝ := g (Fin.cons b y)

lemma wt_succ (ψ : Fock (n+1)) (g : (Fin (n+1) → Bool) → ℝ) :
    wt ψ g = wt (part false ψ) (cons false g) + wt (part true ψ) (cons true g) := sum_bits _

lemma Lip.cons {L : ℝ} {g : (Fin (n+1) → Bool) → ℝ} (h : Lip L g) (b : Bool) :
    Lip L (cons b g) := by
  intro x i c
  have := h (Fin.cons b x) i.succ c
  rwa [← Fin.cons_update] at this

/-- The value uses only the first m bits. -/
def Uses (m : ℕ) (g : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x y, (∀ i : Fin n, i.1 < m → x i = y i) → g x = g y

lemma Uses.cons {m : ℕ} {g : (Fin (n+1) → Bool) → ℝ} (h : Uses (m+1) g) (b : Bool) :
    Uses m (cons b g) := by
  intro x y e
  refine h _ _ fun i => ?_
  refine Fin.cases (fun _ => rfl) (fun j hj => ?_) i
  simpa using e j (by simpa using hj)

lemma wt_zero (g : (Fin n → Bool) → ℝ) : wt 0 g = 0 := by simp [wt]
lemma nrm_zero : nrm (0 : Fock n) = 0 := by simp [nrm]
lemma wt_const (ψ : Fock n) (c : ℝ) : wt ψ (fun _ => c) = nrm ψ * c := by
  simp only [wt, nrm, sum_mul]

lemma nrm_pos {ψ : Fock n} (h : ψ ≠ 0) : 0 < nrm ψ :=
  (nrm_nonneg ψ).lt_of_ne fun e => h (nrm_eq_zero e.symm)

/-- **Exponential moments.** Each exposed site costs a two-point variance of range 2L. -/
theorem Slater.moment {ψ : Fock n} (h : Slater ψ) {m : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {g : (Fin n → Bool) → ℝ} (hg : Lip L g) (hm : Uses m g) (t : ℝ) :
    wt ψ (fun x => Real.exp (t * g x)) ≤
      nrm ψ * Real.exp (t * (wt ψ g / nrm ψ) + m * (t ^ 2 * L ^ 2 / 2)) := by
  have const {k : ℕ} {m : ℕ} {φ : Fock k} {g : (Fin k → Bool) → ℝ} (hg : ∀ x y, g x = g y) :
      wt φ (fun x => Real.exp (t * g x)) ≤
      nrm φ * Real.exp (t * (wt φ g / nrm φ) + m * (t ^ 2 * L ^ 2 / 2)) := by
    by_cases z : φ = 0
    · rw [z, wt_zero, nrm_zero, zero_mul]
    have pos := nrm_pos z
    have e : g = fun _ => g fun _ => false := funext fun x => hg _ _
    rw [e, wt_const, wt_const, mul_div_cancel_left₀ _ pos.ne']
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
      pos.le
  induction n generalizing m with
  | zero => exact const fun x y => hm _ _ fun i => i.elim0
  | succ n ih =>
    rcases m with _ | m
    · exact const fun x y => hm _ _ fun i hi => absurd hi (Nat.not_lt_zero _)
    set κ := t ^ 2 * L ^ 2 / 2 with hκ
    have κ0 : 0 ≤ κ := by positivity
    have e1 (b : Bool) : cons b (fun x => Real.exp (t * g x)) = fun y => Real.exp (t * cons b g y) := rfl
    -- one empty branch
    have single {φ : Fock n} (hφ : Slater φ) (b : Bool) :
        wt φ (fun x => Real.exp (t * cons b g x)) ≤
          nrm φ * Real.exp (t * (wt φ (cons b g) / nrm φ) + (m+1:ℕ) * κ) := by
      refine (ih hφ (hg.cons b) (hm.cons b)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ?_) (nrm_nonneg _))
      push_cast; linarith
    obtain ⟨W, hW, ⟨a, b⟩ | ⟨a, v, b⟩⟩ := h.split
    · rw [wt_succ, wt_succ, nrm_succ, a, b, wt_zero, wt_zero, nrm_zero, add_zero, add_zero,
        add_zero, e1]
      exact single hW false
    obtain ⟨p, hp, hr⟩ := hW.project v
    set r := v - p
    have b : part false ψ = Entropy.cr r W := by rw [b, cr_vsub, hp, sub_zero]
    rw [wt_succ, wt_succ, nrm_succ, a, b, e1, e1]
    have total : nrm (Entropy.cr r W) = len r * nrm W := by
      have := car_norm r W
      rw [hr, nrm_zero] at this
      linarith
    by_cases zW : W = 0
    · rw [zW, cr_zero]; simp [wt_zero, nrm_zero]
    by_cases zr : Entropy.cr r W = 0
    · rw [zr, wt_zero, wt_zero, nrm_zero, zero_add, zero_add, zero_add]
      exact single hW true
    have B := nrm_pos zW
    have A := nrm_pos zr
    set α := nrm (Entropy.cr r W)
    set β := nrm W
    have i0 := ih (hW.cr r) (hg.cons false) (hm.cons false)
    have i1 := ih hW (hg.cons true) (hm.cons true)
    set x0 := wt (Entropy.cr r W) (cons false g)
    set x1 := wt W (cons true g)
    have gap : |x0 / α - x1 / β| ≤ 2 * L := by
      have g1 := branch_lip hW hr (hg.cons false)
      have lr : len r = α / β := by rw [total, mul_div_cancel_right₀ _ B.ne']
      rw [lr] at g1
      have g2 : |wt W (cons false g) - x1| ≤ L * β := by
        have : wt W (cons false g) - x1 = ∑ x, ‖W x‖ ^ 2 * (cons false g x - cons true g x) := by
          simp only [x1, wt, ← sum_sub_distrib, mul_sub]
        rw [this]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        simp only [β, nrm, mul_sum]
        refine sum_le_sum fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖W x‖ ^ 2), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := hg (Fin.cons true x) 0 false
        rwa [Fin.update_cons_zero] at this
      have s : x0 / α - x1 / β = (x0 - α / β * wt W (cons false g)) / α +
          (wt W (cons false g) - x1) / β := by field_simp; ring
      rw [s]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_div, abs_of_pos A, abs_of_pos B]
      have := (div_le_iff₀ A).mpr g1
      have := (div_le_iff₀ B).mpr g2
      linarith
    have ab : 0 < α + β := by positivity
    have tp := two_point (p := α / (α+β)) (q := β / (α+β)) (by positivity) (by positivity)
      (by field_simp) gap t
    have mean : α / (α+β) * (x0 / α) + β / (α+β) * (x1 / β) = (x0 + x1) / (α+β) := by
      field_simp
    rw [mean, ← hκ] at tp
    calc _ ≤ _ := add_le_add i0 i1
      _ = (α+β) * Real.exp (m * κ) * (α / (α+β) * Real.exp (t * (x0/α)) +
          β / (α+β) * Real.exp (t * (x1/β))) := by
        change α * _ + β * _ = _
        rw [Real.exp_add, Real.exp_add]
        change α * (Real.exp (t * (x0/α)) * _) + β * (Real.exp (t * (x1/β)) * _) = _
        field_simp
      _ ≤ (α+β) * Real.exp (m * κ) * Real.exp (t * ((x0 + x1) / (α+β)) + κ) :=
        mul_le_mul_of_nonneg_left tp (by positivity)
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf

end Entropy

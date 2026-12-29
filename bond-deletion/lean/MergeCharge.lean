import Std

/-!
# Charging and products on binary merger trees
Sinity, with OpenAI Codex (AI-assisted formalization).

A label can distinguish occurrences even when all scales coincide. The external
argument of a fold is the death scale. Children die at their parent's birth.
-/

namespace MergeCharge
open Lean.Grind OrderedRing Field.IsOrdered
attribute [local instance] Semiring.natCast
set_option autoImplicit false

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem div_pos {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < x / y := by
  rw [Field.div_eq_mul_inv]
  exact mul_pos hx (inv_pos_iff.mpr hy)

theorem mul_mono {a b c d : R} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  Std.le_trans (mul_le_mul_of_nonneg_right hab hc)
    (mul_le_mul_of_nonneg_left hcd (Std.le_trans ha hab))

/-- Only the additive law and the tangent bound for the exponential, and a
right inverse on the positive half-line. No logarithmic inequalities assumed. -/
structure ExpLog (R : Type) [Field R] [LE R] [LT R] where
  exp : R → R
  log : R → R
  add : ∀ x y, exp (x + y) = exp x * exp y
  tangent : ∀ x, 1 + x ≤ exp x
  cancel : ∀ {x}, 0 < x → exp (log x) = x

theorem ExpLog.mono (E : ExpLog R) {x y : R} (h : x ≤ y) : E.exp x ≤ E.exp y := by
  have hp : 0 ≤ E.exp x := by
    have hx : x = x / 2 + x / 2 := by grind
    rw [hx, E.add, ← Semiring.pow_two]
    exact sq_nonneg
  have h1 : 1 ≤ E.exp (y - x) := by have := E.tangent (y - x); grind
  have h2 := mul_le_mul_of_nonneg_left h1 hp
  rw [← E.add, show x + (y - x) = y by grind, Semiring.mul_one] at h2
  exact h2

theorem inv_mono {a b : R} (ha : 0 < a) (hab : a ≤ b) : 1 / b ≤ 1 / a := by
  have hb := Std.lt_of_lt_of_le ha hab
  have hh := mul_le_mul_of_nonneg_right hab (Std.le_of_lt (inv_pos_iff.mpr hb))
  rw [Field.mul_inv_cancel (Preorder.ne_of_gt hb)] at hh
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, le_mul_inv_iff_mul_le _ _ ha]
  grind

section
variable [Min R] [Std.LawfulOrderMin R]

/-- Truncate before applying the tangent inequality. -/
theorem log_trim_le (E : ExpLog R) {b m s : R} (hb : 0 < b) (hm : b ≤ m) (hs : b ≤ s) :
    E.log (min m s / b) ≤ m * (1 / b - 1 / s) := by
  have hu : b ≤ min m s := Std.le_min_iff.mpr ⟨hm, hs⟩
  have hp := Std.lt_of_lt_of_le hb hu
  have ht := E.tangent (E.log (min m s / b))
  rw [E.cancel (div_pos hp hb)] at ht
  have h1 := inv_mono hb hu
  have h2 := inv_mono hp (Std.min_le_right (a := m) (b := s))
  have h3 := mul_mono (Std.le_of_lt hp) (show 0 ≤ 1 / b - 1 / min m s by grind)
    Std.min_le_left (show 1 / b - 1 / min m s ≤ 1 / b - 1 / s by grind)
  have he : min m s * (1 / b - 1 / min m s) = min m s / b - 1 := by
    simp only [Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel (Preorder.ne_of_gt hp)
    grind
  grind

end

inductive Tree (α R : Type) where
  | leaf (label : α)
  | join (label : α) (birth : R) (left right : Tree α R)

namespace Tree

variable {α : Type} {h s : R} {t : Tree α R}

def leaves : Tree α R → Nat
  | leaf _ => 1
  | join _ _ l r => l.leaves + r.leaves

def nodes : Tree α R → Nat
  | leaf _ => 1
  | join _ _ l r => 1 + l.nodes + r.nodes

omit [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem nodes_eq (t : Tree α R) : t.nodes + 1 = 2 * t.leaves := by
  induction t <;> simp only [nodes, leaves] <;> omega

theorem nodes_cast (t : Tree α R) : (Nat.cast t.nodes : R) = 2 * Nat.cast t.leaves - 1 := by
  induction t <;> simp only [nodes, leaves, Semiring.natCast_add, Semiring.natCast_one] <;> grind

def birth (h : R) : Tree α R → R
  | leaf _ => h
  | join _ b _ _ => b

def mass (h : R) : Tree α R → R
  | leaf _ => h
  | join _ b l r => b + l.mass h + r.mass h

/-- Includes positivity at every leaf. No strict separation required. -/
def Valid (h : R) : Tree α R → R → Prop
  | leaf _, s => 0 < h ∧ h ≤ s
  | join _ b l r, s => b ≤ s ∧ l.Valid h b ∧ r.Valid h b

theorem Valid.bounds (v : t.Valid h s) :
    0 < h ∧ h ≤ t.birth h ∧ t.birth h ≤ s ∧ t.birth h ≤ t.mass h := by
  induction t generalizing s with
  | leaf a => exact ⟨v.1, Std.le_refl _, v.2, Std.le_refl _⟩
  | join a b l r il ir =>
    obtain ⟨hp, hl, hbl, hml⟩ := il v.2.1
    obtain ⟨_, hr, _, hmr⟩ := ir v.2.2
    exact ⟨hp, Std.le_trans hl hbl, v.1, by simp only [birth, mass]; grind⟩

theorem Valid.pos (v : t.Valid h s) : 0 < t.birth h :=
  Std.lt_of_lt_of_le v.bounds.1 v.bounds.2.1

theorem Valid.death_pos (v : t.Valid h s) : 0 < s :=
  Std.lt_of_lt_of_le v.pos v.bounds.2.2.1

/-- Fold over all clusters, including the root and all singletons. -/
def prod (f : Tree α R → R → R) : Tree α R → R → R
  | leaf a, s => f (leaf a) s
  | join a b l r, s => f (join a b l r) s * l.prod f b * r.prod f b

def sum (f : Tree α R → R → R) : Tree α R → R → R
  | leaf a, s => f (leaf a) s
  | join a b l r, s => f (join a b l r) s + l.sum f b + r.sum f b

theorem Valid.mass_pos (v : t.Valid h s) : 0 < t.mass h :=
  Std.lt_of_lt_of_le v.pos v.bounds.2.2.2

section
variable [Min R] [Std.LawfulOrderMin R]

def trim (h : R) (t : Tree α R) (s : R) := min (t.mass h) s / t.birth h

theorem Valid.trim_pos (v : t.Valid h s) : 0 < t.trim h s := by
  exact div_pos (Std.lt_min_iff.mpr ⟨v.mass_pos, v.death_pos⟩) v.pos

end

/-- A charge that cancels at every child-parent interface. -/
def charge (h : R) (t : Tree α R) (s : R) := t.mass h * (1 / t.birth h - 1 / s)

theorem charge_sum (v : t.Valid h s) :
    t.sum (charge h) s = 2 * (t.leaves : R) - 1 - t.mass h / s := by
  induction t generalizing s with
  | leaf a =>
    have hh := Field.mul_inv_cancel (Preorder.ne_of_gt v.bounds.1)
    simp only [sum, leaves, charge, birth, mass, Semiring.natCast_one, Field.div_eq_mul_inv]
    grind
  | join a b l r il ir =>
    have hb := Field.mul_inv_cancel (Preorder.ne_of_gt (show 0 < b from v.pos))
    rw [sum, il v.2.1, ir v.2.2]
    simp only [charge, birth, mass, leaves, Semiring.natCast_add, Field.div_eq_mul_inv]
    grind

section
variable [Min R] [Std.LawfulOrderMin R]

theorem log_sum_le (E : ExpLog R) (v : t.Valid h s) :
    t.sum (fun u d => E.log (u.trim h d)) s ≤ 2 * (t.leaves : R) - 1 - t.mass h / s := by
  rw [← charge_sum v]
  induction t generalizing s with
  | leaf a => exact log_trim_le E v.pos v.bounds.2.2.2 v.bounds.2.2.1
  | join a b l r il ir =>
    have hc : E.log ((join a b l r).trim h s) ≤ charge h (join a b l r) s :=
      log_trim_le E v.pos v.bounds.2.2.2 v.bounds.2.2.1
    have hl := il v.2.1
    have hr := ir v.2.2
    rw [sum, sum]
    grind

theorem trim_product_eq (E : ExpLog R) (v : t.Valid h s) :
    t.prod (fun u d => u.trim h d ^ 2) s =
      E.exp (2 * t.sum (fun u d => E.log (u.trim h d)) s) := by
  have aux (x : R) (hx : 0 < x) : E.exp (2 * E.log x) = x ^ 2 := by
    rw [show 2 * E.log x = E.log x + E.log x by grind, E.add, E.cancel hx, Semiring.pow_two]
  induction t generalizing s with
  | leaf a => exact (aux _ v.trim_pos).symm
  | join a b l r il ir =>
    rw [prod, sum, Semiring.left_distrib, Semiring.left_distrib, E.add, E.add,
      aux _ v.trim_pos, il v.2.1, ir v.2.2]

theorem trim_product_le (E : ExpLog R) (v : t.Valid h s) :
    t.prod (fun u d => u.trim h d ^ 2) s ≤
      E.exp (2 * (2 * (t.leaves : R) - 1 - t.mass h / s)) := by
  rw [trim_product_eq E v]
  exact E.mono (mul_le_mul_of_nonneg_left (log_sum_le E v) (by grind))

end

/-- A profile need only be positive on positive scales. -/
def ratio (p : R → R) (a b : R) := p b / p a

def arm (p : R → R) (h : R) (t : Tree α R) (s : R) := ratio p (t.birth h) s

/-- One factor per internal vertex, retaining repeated lengths. -/
def mergers (p : R → R) (h : R) : Tree α R → R
  | leaf _ => 1
  | join _ b l r => ratio p h b * l.mergers p h * r.mergers p h

variable {p : R → R}

theorem ratio_chain {b : R} (hb : 0 < p b) :
    ratio p b s * ratio p h b = ratio p h s := by
  simp only [ratio, Field.div_eq_mul_inv]
  have := Field.inv_mul_cancel (Preorder.ne_of_gt hb)
  grind

theorem arm_product (hp : ∀ x, 0 < x → 0 < p x) (v : t.Valid h s) :
    t.prod (arm p h) s = ratio p h s * t.mergers p h := by
  induction t generalizing s with
  | leaf a => exact (Semiring.mul_one _).symm
  | join a b l r il ir =>
    rw [prod, il v.2.1, ir v.2.2, mergers, arm, birth]
    have hc := ratio_chain (h := h) (s := s) (hp b v.pos)
    rw [← hc]
    grind

/-- Local estimates concern precisely the occurrences in this tree. -/
def Every (P : Tree α R → R → Prop) : Tree α R → R → Prop
  | leaf a, s => P (leaf a) s
  | join a b l r, s => P (join a b l r) s ∧ l.Every P b ∧ r.Every P b

theorem prod_mono {f g : Tree α R → R → R}
    (H : t.Every (fun u d => 0 ≤ f u d ∧ f u d ≤ g u d) s) :
    0 ≤ t.prod f s ∧ t.prod f s ≤ t.prod g s := by
  induction t generalizing s with
  | leaf a => exact H
  | join a b l r il ir =>
    obtain ⟨⟨hf, hfg⟩, hl, hr⟩ := H
    obtain ⟨pl, ql⟩ := il hl
    obtain ⟨pr, qr⟩ := ir hr
    exact ⟨mul_nonneg (mul_nonneg hf pl) pr,
      mul_mono (mul_nonneg hf pl) pr (mul_mono hf pl hfg ql) qr⟩

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem prod_split (t : Tree α R) (s C : R) (f g : Tree α R → R → R) :
    t.prod (fun u d => C * f u d * g u d) s =
      C ^ t.nodes * t.prod f s * t.prod g s := by
  induction t generalizing s with
  | leaf a => rw [prod, prod, prod, nodes, Semiring.pow_one]
  | join a b l r il ir =>
    rw [prod, prod, prod, il, ir, nodes, Semiring.pow_add, Semiring.pow_add,
      Semiring.pow_one]
    grind

variable {C : R} {f : Tree α R → R → R}

theorem weight_nonneg (hp : ∀ x, 0 < x → 0 < p x) (v : t.Valid h s) (hC : 0 ≤ C) :
    0 ≤ C ^ t.nodes * (ratio p h s * t.mergers p h) := by
  rw [← arm_product hp v]
  induction t generalizing s with
  | leaf a =>
    rw [nodes, Semiring.pow_one, prod]
    exact mul_nonneg hC (Std.le_of_lt (div_pos (hp _ v.death_pos) (hp _ v.pos)))
  | join a b l r il ir =>
    have hroot : 0 ≤ C * arm p h (join a b l r) s :=
      mul_nonneg hC (Std.le_of_lt (div_pos (hp _ v.death_pos) (hp _ v.pos)))
    have hh := mul_nonneg (mul_nonneg hroot (il v.2.1)) (ir v.2.2)
    rw [nodes, Semiring.pow_add, Semiring.pow_add, Semiring.pow_one, prod]
    grind

variable [Min R]

def Estimates (C : R) (p : R → R) (h : R) (f : Tree α R → R → R) :=
  Every (fun u d => 0 ≤ f u d ∧ f u d ≤ C * arm p h u d * u.trim h d ^ 2)

/-- Insert any proven upper bound for trimming. -/
theorem product_of_trim {B : R} (hp : ∀ x, 0 < x → 0 < p x) (v : t.Valid h s)
    (hC : 0 ≤ C) (hf : Estimates C p h f t s)
    (ht : t.prod (fun u d => u.trim h d ^ 2) s ≤ B) :
    t.prod f s ≤ C ^ t.nodes * (ratio p h s * t.mergers p h) * B := by
  have hh := (prod_mono hf).2
  rw [prod_split t s C (arm p h) (fun u d => u.trim h d ^ 2), arm_product hp v] at hh
  exact Std.le_trans hh (mul_le_mul_of_nonneg_left ht (weight_nonneg hp v hC))

variable [Std.LawfulOrderMin R]

theorem product_le (E : ExpLog R) (hp : ∀ x, 0 < x → 0 < p x) (v : t.Valid h s)
    (hC : 0 ≤ C) (hf : Estimates C p h f t s) :
    t.prod f s ≤ C ^ t.nodes * (ratio p h s * t.mergers p h) *
      E.exp (2 * (2 * (t.leaves : R) - 1 - t.mass h / s)) :=
  product_of_trim hp v hC hf (trim_product_le E v)

/-! ## An elementary alternative without exponential or logarithm data

Keeping the factor 1 + mass/death on the left allows the two child factors
to pay for all trimming at their parent.
-/

theorem trim_local (v : t.Valid h s) :
    t.trim h s * (1 + t.mass h / s) ≤ 2 * (t.mass h / t.birth h) := by
  have hn := Std.le_of_lt (inv_pos_iff.mpr v.pos)
  have hl := mul_le_mul_of_nonneg_right
    (show min (t.mass h) s ≤ t.mass h from Std.min_le_left) hn
  have hr := mul_le_mul_of_nonneg_right
    (show min (t.mass h) s ≤ s from Std.min_le_right)
    (mul_nonneg (mul_nonneg hn (Std.le_of_lt v.mass_pos))
      (Std.le_of_lt (inv_pos_iff.mpr v.death_pos)))
  have he := Field.mul_inv_cancel (Preorder.ne_of_gt v.death_pos)
  have hs : s * ((t.birth h)⁻¹ * t.mass h * s⁻¹) = (t.birth h)⁻¹ * t.mass h := by
    rw [← Semiring.mul_assoc, CommSemiring.mul_comm s, Semiring.mul_assoc, he, Semiring.mul_one]
  rw [hs] at hr
  simp only [trim, Field.div_eq_mul_inv]
  grind

theorem trim_paid (v : t.Valid h s) :
    0 ≤ t.prod (trim h) s ∧
    t.prod (trim h) s * (1 + t.mass h / s) ≤ 2 ^ t.nodes := by
  induction t generalizing s with
  | leaf a =>
    refine ⟨Std.le_of_lt v.trim_pos, Std.le_trans (trim_local v) ?_⟩
    rw [mass, birth, nodes, Semiring.pow_one, Field.div_eq_mul_inv,
      Field.mul_inv_cancel (Preorder.ne_of_gt v.bounds.1), Semiring.mul_one]
    exact Std.le_refl _
  | join a b l r il ir =>
    obtain ⟨hl, el⟩ := il v.2.1
    obtain ⟨hr, er⟩ := ir v.2.2
    have hb : 0 < b := v.pos
    have pl := div_pos (Valid.mass_pos v.2.1) hb
    have pr := div_pos (Valid.mass_pos v.2.2) hb
    have he : (join a b l r).mass h / b ≤ (1 + l.mass h / b) * (1 + r.mass h / b) := by
      have hh := mul_pos pl pr
      have := Field.mul_inv_cancel (Preorder.ne_of_gt hb)
      simp only [mass, Field.div_eq_mul_inv] at hh ⊢
      grind
    have h1 := mul_le_mul_of_nonneg_right (trim_local v) (mul_nonneg hl hr)
    have h2 := mul_le_mul_of_nonneg_left he
      (show 0 ≤ 2 * (l.prod (trim h) b * r.prod (trim h) b) from
        mul_nonneg (by grind) (mul_nonneg hl hr))
    have h3 := mul_mono (mul_nonneg hl (by grind)) (mul_nonneg hr (by grind)) el er
    refine ⟨mul_nonneg (mul_nonneg (Std.le_of_lt v.trim_pos) hl) hr, ?_⟩
    rw [prod, nodes, Semiring.pow_add, Semiring.pow_add, Semiring.pow_one]
    rw [birth] at h1
    grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
  [Min R] [Std.LawfulOrderMin R] in
theorem prod_square (t : Tree α R) (f : Tree α R → R → R) (s : R) :
    t.prod (fun u d => f u d ^ 2) s = (t.prod f s) ^ 2 := by
  induction t generalizing s with
  | leaf a => rfl
  | join a b l r il ir => rw [prod, prod, il, ir]; grind

theorem trim_product_four (v : t.Valid h s) :
    t.prod (fun u d => u.trim h d ^ 2) s ≤ 4 ^ t.nodes := by
  obtain ⟨hn, hu⟩ := trim_paid v
  have ht := mul_nonneg hn (Std.le_of_lt (div_pos v.mass_pos v.death_pos))
  have hh : t.prod (trim h) s ≤ 2 ^ t.nodes := by grind
  have he (n : Nat) : (2 : R) ^ n * 2 ^ n = 4 ^ n := by
    induction n with
    | zero => simp only [Semiring.pow_zero, Semiring.mul_one]
    | succ n ih => simp only [Semiring.pow_succ]; grind
  rw [prod_square, Semiring.pow_two, ← he]
  exact mul_mono hn hn hh hh

theorem product_four (hp : ∀ x, 0 < x → 0 < p x) (v : t.Valid h s)
    (hC : 0 ≤ C) (hf : Estimates C p h f t s) :
    t.prod f s ≤ C ^ t.nodes * (ratio p h s * t.mergers p h) * 4 ^ t.nodes :=
  product_of_trim hp v hC hf (trim_product_four v)

end Tree
end MergeCharge

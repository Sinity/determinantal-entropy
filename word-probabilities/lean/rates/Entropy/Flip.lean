import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Entropy cost of an independent random permutation. Natural logarithms. -/
noncomputable section
namespace Flip
open Finset
variable {α β : Type*} [Fintype α] [Fintype β]

structure Law (p : α → ℝ) : Prop where
  nn : ∀ x, 0 ≤ p x
  mass : ∑ x, p x = 1

def Z (q : ℝ) (p : α → ℝ) : ℝ := ∑ x, p x ^ q
def H (q : ℝ) (p : α → ℝ) := Real.log (Z q p) / (1 - q)

variable {p : α → ℝ} {w : β → ℝ} {q : ℝ}

lemma Law.atom (hp : Law p) : ∃ x, 0 < p x := by
  by_contra! h
  have := sum_nonpos (s := univ) (fun i _ => h i)
  rw [hp.mass] at this
  exact one_pos.not_ge this

lemma Law.Zpos (hp : Law p) (q : ℝ) : 0 < Z q p := by
  obtain ⟨x, hx⟩ := hp.atom
  exact sum_pos' (fun y _ => Real.rpow_nonneg (hp.nn y) q)
    ⟨x, mem_univ _, Real.rpow_pos_of_pos hx q⟩

/-- σ indexes the inverse permutations, acting on output words. -/
def mix (σ : β → Equiv.Perm α) (w : β → ℝ) (p : α → ℝ) (x : α) :=
  ∑ b, w b * p (σ b x)

variable (σ : β → Equiv.Perm α)

lemma weighted (hw : Law w) (f : α → ℝ) :
    ∑ x, mix σ w f x = ∑ x, f x := by
  unfold mix
  rw [sum_comm]
  simp_rw [← mul_sum, Equiv.sum_comp (σ _) f]
  rw [← sum_mul, hw.mass, one_mul]

theorem Law.mixLaw (hw : Law w) (hp : Law p) : Law (mix σ w p) :=
  ⟨fun _ => sum_nonneg fun b _ => mul_nonneg (hw.nn b) (hp.nn _),
    (weighted σ hw p).trans hp.mass⟩

lemma average (hw : Law w) (hp : Law p) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ici 0) f) :
    ∑ x, f (p x) ≤ ∑ x, f (mix σ w p x) := by
  calc
    _ = ∑ x, mix σ w (fun y => f (p y)) x := (weighted σ hw _).symm
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      simpa only [smul_eq_mul, mix] using
        hf.le_map_sum (w := w) (p := fun b => p (σ b x))
          (fun b _ => hw.nn b) hw.mass (fun _ _ => hp.nn _)

lemma joint (hw : Law w) (hp : Law p) (q : ℝ) :
    ∑ x, ∑ b, (w b * p (σ b x)) ^ q = Z q w * Z q p := by
  rw [sum_comm]
  unfold Z
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [Real.mul_rpow (hw.nn b) (hp.nn _), ← mul_sum]
  rw [Equiv.sum_comp (σ b) (fun x => p x ^ q)]

theorem powers_high (hw : Law w) (hp : Law p) (hq : 1 ≤ q) :
    Z q w * Z q p ≤ Z q (mix σ w p) ∧ Z q (mix σ w p) ≤ Z q p := by
  constructor
  · rw [← joint σ hw hp q]
    exact sum_le_sum fun x _ => Real.sum_rpow_le_rpow_sum univ
      (fun b _ => mul_nonneg (hw.nn b) (hp.nn (σ b x))) hq
  · calc
      _ ≤ ∑ x, mix σ w (fun y => p y ^ q) x := by
        refine sum_le_sum fun x _ => ?_
        simpa only [smul_eq_mul, mix] using
          (convexOn_rpow hq).map_sum_le (w := w) (p := fun b => p (σ b x))
            (fun b _ => hw.nn b) hw.mass (fun _ _ => hp.nn _)
      _ = _ := weighted σ hw _

theorem powers_low (hw : Law w) (hp : Law p) (hq : 0 < q) (hl : q ≤ 1) :
    Z q p ≤ Z q (mix σ w p) ∧ Z q (mix σ w p) ≤ Z q w * Z q p := by
  refine ⟨average σ hw hp (Real.concaveOn_rpow hq.le hl), ?_⟩
  rw [← joint σ hw hp q]
  exact sum_le_sum fun x _ => Real.rpow_sum_le_sum_rpow univ
    (fun b _ => mul_nonneg (hw.nn b) (hp.nn (σ b x))) hq hl

theorem mixture (hw : Law w) (hp : Law p) (hq : 0 < q) (hne : q ≠ 1) :
    H q (mix σ w p) - H q p ∈ Set.Icc 0 (H q w) := by
  have a := hw.Zpos q
  have b := hp.Zpos q
  have c := (Law.mixLaw σ hw hp).Zpos q
  unfold H
  rw [Set.mem_Icc, sub_nonneg, sub_le_iff_le_add, ← add_div, ← Real.log_mul a.ne' b.ne']
  rcases lt_or_gt_of_ne hne with l | g
  · obtain ⟨u,v⟩ := powers_low σ hw hp hq l.le
    exact ⟨div_le_div_of_nonneg_right (Real.log_le_log b u) (sub_nonneg.mpr l.le),
      div_le_div_of_nonneg_right (Real.log_le_log c v) (sub_nonneg.mpr l.le)⟩
  · obtain ⟨u,v⟩ := powers_high σ hw hp g.le
    exact ⟨div_le_div_of_nonpos_of_le (sub_nonpos.mpr g.le) (Real.log_le_log c v),
      div_le_div_of_nonpos_of_le (sub_nonpos.mpr g.le) (Real.log_le_log (mul_pos a b) u)⟩

theorem group {G : Type*} [Group G] [Fintype G] {a b : G → ℝ}
    (ha : Law a) (hb : Law b) (hq : 0 < q) (hne : q ≠ 1) :
    H q (fun x => ∑ y, a y * b (y⁻¹ * x)) - H q b ∈ Set.Icc 0 (H q a) :=
  mixture (fun y => Equiv.mulLeft y⁻¹) ha hb hq hne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def iid (ι : Type*) [Fintype ι] (p : α → ℝ) (x : ι → α) := ∏ i, p (x i)

theorem iidLaw (ι : Type*) [Fintype ι] [DecidableEq ι] (hp : Law p) :
    Law (iid ι p) := by
  refine ⟨fun x => prod_nonneg fun i _ => hp.nn _, ?_⟩
  simpa [iid, hp.mass] using
    (Fintype.prod_sum (κ := fun _ : ι => α) (fun _ a => p a)).symm

theorem iidZ (ι : Type*) [Fintype ι] [DecidableEq ι] (hp : Law p) (q : ℝ) :
    Z q (iid ι p) = (Z q p) ^ Fintype.card ι := by
  unfold Z iid
  simp_rw [← Real.finsetProd_rpow univ _ (fun i _ => hp.nn _) q]
  simpa using (Fintype.prod_sum (κ := fun _ : ι => α) (fun _ a => p a ^ q)).symm

theorem iidH (ι : Type*) [Fintype ι] [DecidableEq ι] (hp : Law p) (q : ℝ) :
    H q (iid ι p) = Fintype.card ι * H q p := by
  rw [H, iidZ ι hp, Real.log_pow, H, mul_div_assoc]

def bit (d : ℝ) (b : Bool) : ℝ := if b then d else 1 - d
lemma bitLaw {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) : Law (bit d) := by
  constructor
  · intro b
    cases b
    · exact sub_nonneg.mpr hd.2
    · exact hd.1
  · simp [bit]

def toggle (b : ι → Bool) : Equiv.Perm (ι → Bool) :=
  let f := fun (x : ι → Bool) i => Bool.xor (b i) (x i)
  have h : Function.Involutive f := by
    intro x
    funext i
    simp [f]
  ⟨f, f, h, h⟩

def channel (d : ℝ) (a : (ι → Bool) → ℝ) := mix toggle (iid ι (bit d)) a

variable {a : (ι → Bool) → ℝ} {d : ℝ}

theorem bitFlip (ha : Law a) (hd : d ∈ Set.Icc (0 : ℝ) 1) (hq : 0 < q) (hne : q ≠ 1) :
    H q (channel d a) - H q a ∈ Set.Icc 0 (Fintype.card ι * H q (bit d)) := by
  rw [← iidH ι (bitLaw hd)]
  exact mixture toggle (iidLaw ι (bitLaw hd)) ha hq hne

#print axioms powers_high
#print axioms powers_low
#print axioms mixture
#print axioms group
#print axioms iidLaw
#print axioms iidZ
#print axioms iidH
#print axioms bitFlip
end Flip

namespace Flip
open Finset
variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι]
variable {p : α → ℝ} {w : β → ℝ} {a : (ι → Bool) → ℝ} {d : ℝ}

theorem channelLaw (ha : Law a) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    Law (channel d a) := Law.mixLaw toggle (iidLaw ι (bitLaw hd)) ha

theorem channel_pos (ha : Law a) (hd : d ∈ Set.Ioo (0 : ℝ) 1) (x : ι → Bool) :
    0 < channel d a x := by
  obtain ⟨y, hy⟩ := ha.atom
  let b := fun i => Bool.xor (y i) (x i)
  have he : toggle b x = y := by
    funext i
    change Bool.xor (Bool.xor (y i) (x i)) (x i) = y i
    cases y i <;> cases x i <;> rfl
  have hw : ∀ z, 0 < iid ι (bit d) z := by
    intro z
    refine prod_pos fun i _ => ?_
    cases z i
    · exact sub_pos.mpr hd.2
    · exact hd.1
  unfold channel mix
  refine sum_pos' (fun z _ => mul_nonneg (hw z).le (ha.nn _)) ⟨b, mem_univ _, ?_⟩
  rw [he]
  exact mul_pos (hw _) hy

def S (p : α → ℝ) := ∑ x, Real.negMulLog (p x)

lemma merge {v : β → ℝ} (hv : ∀ b, 0 ≤ v b) :
    Real.negMulLog (∑ b, v b) ≤ ∑ b, Real.negMulLog (v b) := by
  simp only [Real.negMulLog_eq_neg, sum_neg_distrib, neg_le_neg_iff]
  rw [sum_mul]
  refine sum_le_sum fun b _ => ?_
  rcases (hv b).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left
      (Real.log_le_log h (single_le_sum (fun i _ => hv i) (mem_univ b))) h.le

theorem shannon (σ : β → Equiv.Perm α) (hw : Law w) (hp : Law p) :
    S (mix σ w p) - S p ∈ Set.Icc 0 (S w) := by
  refine ⟨sub_nonneg.mpr (average σ hw hp Real.concaveOn_negMulLog),
    sub_le_iff_le_add.mpr ?_⟩
  calc
    _ ≤ ∑ x, ∑ b, Real.negMulLog (w b * p (σ b x)) :=
      sum_le_sum fun x _ => merge (fun b => mul_nonneg (hw.nn b) (hp.nn (σ b x)))
    _ = S w + S p := by
      simp_rw [Real.negMulLog_mul, sum_add_distrib]
      congr 1
      · rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [← sum_mul, Equiv.sum_comp (σ b) p, hp.mass, one_mul]
      · exact weighted σ hw (fun y => Real.negMulLog (p y))

lemma expandS (f : ι → ℝ) :
    Real.negMulLog (∏ i, f i) =
      ∑ i, ∏ j, f j * (if j = i then -Real.log (f j) else 1) := by
  simp_rw [prod_mul_distrib]
  have hi : ∀ i : ι, (∏ j, if j = i then -Real.log (f j) else 1) = -Real.log (f i) := by
    intro i
    rw [prod_eq_single_of_mem i (mem_univ _) (fun j _ h => ite_eq_right h), ite_eq_left rfl]
  simp_rw [hi, ← mul_sum, sum_neg_distrib, mul_neg, Real.negMulLog_eq_neg]
  by_cases h : ∀ i ∈ univ, f i ≠ 0
  · rw [Real.log_prod h]
  · push Not at h
    obtain ⟨i, hi', hz⟩ := h
    rw [prod_eq_zero hi' hz, zero_mul, zero_mul]

theorem iidS (ι : Type*) [Fintype ι] [DecidableEq ι] (hp : Law p) :
    S (iid ι p) = Fintype.card ι * S p := by
  unfold S iid
  simp_rw [expandS]
  rw [sum_comm]
  calc
    _ = ∑ _i : ι, S p := by
      refine sum_congr rfl fun i _ => ?_
      rw [← Fintype.prod_sum (κ := fun _ : ι => α)
        (fun j x => p x * (if j = i then -Real.log (p x) else 1))]
      rw [prod_eq_single_of_mem i (mem_univ _)]
      · simp [S, Real.negMulLog_eq_neg]
      · intro j _ h
        simp [h, hp.mass]
    _ = _ := by simp [S]

theorem bitFlip_one (ha : Law a) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    S (channel d a) - S a ∈ Set.Icc 0 (Fintype.card ι * S (bit d)) := by
  rw [← iidS ι (bitLaw hd)]
  exact shannon toggle (iidLaw ι (bitLaw hd)) ha

#print axioms channelLaw
#print axioms channel_pos
#print axioms shannon
#print axioms iidS
#print axioms bitFlip_one
end Flip

namespace Flip
open Finset
variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι]
variable [Nonempty α] [Nonempty β]
variable {p : α → ℝ} {w : β → ℝ} {a : (ι → Bool) → ℝ} {d : ℝ}

def peak (p : α → ℝ) := univ.sup' univ_nonempty p
def minH (p : α → ℝ) := -Real.log (peak p)

lemma le_peak (p : α → ℝ) (x : α) : p x ≤ peak p :=
  le_sup' p (mem_univ x)

lemma attains (p : α → ℝ) : ∃ x, peak p = p x := by
  obtain ⟨x, _, h⟩ := exists_mem_eq_sup' univ_nonempty p
  exact ⟨x, h⟩

lemma peak_pos (hp : Law p) : 0 < peak p := by
  obtain ⟨x, hx⟩ := hp.atom
  exact hx.trans_le (le_peak p x)

theorem peak_mix (σ : β → Equiv.Perm α) (hw : Law w) (hp : Law p) :
    peak w * peak p ≤ peak (mix σ w p) ∧ peak (mix σ w p) ≤ peak p := by
  constructor
  · obtain ⟨b, hb⟩ := attains w
    obtain ⟨x, hx⟩ := attains p
    refine le_trans ?_ (le_peak (mix σ w p) ((σ b).symm x))
    unfold mix
    rw [hb, hx]
    have h := single_le_sum (f := fun y => w y * p (σ y ((σ b).symm x)))
      (fun y _ => mul_nonneg (hw.nn y) (hp.nn _)) (mem_univ b)
    simpa only [Equiv.apply_symm_apply] using h
  · obtain ⟨x, hx⟩ := attains (mix σ w p)
    rw [hx]
    calc
      _ ≤ ∑ b, w b * peak p :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (le_peak p _) (hw.nn b)
      _ = _ := by rw [← sum_mul, hw.mass, one_mul]

theorem minimum (σ : β → Equiv.Perm α) (hw : Law w) (hp : Law p) :
    minH (mix σ w p) - minH p ∈ Set.Icc 0 (minH w) := by
  obtain ⟨l,u⟩ := peak_mix σ hw hp
  have v := Real.log_le_log (mul_pos (peak_pos hw) (peak_pos hp)) l
  rw [Real.log_mul (peak_pos hw).ne' (peak_pos hp).ne'] at v
  have z := Real.log_le_log (peak_pos (Law.mixLaw σ hw hp)) u
  unfold minH
  constructor <;> linarith

theorem iidMinH (ι : Type*) [Fintype ι] [DecidableEq ι] (hp : Law p) :
    minH (iid ι p) = Fintype.card ι * minH p := by
  have h : peak (iid ι p) = peak p ^ Fintype.card ι := by
    apply le_antisymm
    · obtain ⟨x, hx⟩ := attains (iid ι p)
      rw [hx]
      calc
        _ ≤ ∏ _i : ι, peak p :=
          prod_le_prod₀ (fun i _ => hp.nn (x i)) fun i _ => le_peak p _
        _ = _ := by simp
    · obtain ⟨x, hx⟩ := attains p
      rw [hx]
      simpa [iid] using le_peak (iid ι p) (fun _ => x)
  rw [minH, h, Real.log_pow, minH, mul_neg]

theorem bitFlip_inf (ha : Law a) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    minH (channel d a) - minH a ∈ Set.Icc 0 (Fintype.card ι * minH (bit d)) := by
  rw [← iidMinH ι (bitLaw hd)]
  exact minimum toggle (iidLaw ι (bitLaw hd)) ha

#print axioms minimum
#print axioms iidMinH
#print axioms bitFlip_inf
end Flip

namespace Flip
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def row (K : Matrix ι ι ℂ) (i : ι) (b : Bool) : ι → ℂ :=
  if b then K i else (1 : Matrix ι ι ℂ) i - K i

def pattern (K : Matrix ι ι ℂ) (x : ι → Bool) : Matrix ι ι ℂ :=
  Matrix.of fun i => row K i (x i)

def noisy (d : ℝ) (K : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (d : ℂ) • (1 : Matrix ι ι ℂ) + (1 - 2 * (d : ℂ)) • K

def mass (K : Matrix ι ι ℂ) (x : ι → Bool) := (pattern K x).det.re

theorem det_sum (K : Matrix ι ι ℂ) : ∑ x, (pattern K x).det = 1 := by
  have h : (fun i => ∑ b, row K i b) = (1 : Matrix ι ι ℂ) := by
    funext i
    simp [row]
  let D := (Matrix.detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap
  have e := D.map_sum (α := fun _ => Bool) (row K)
  rw [h] at e
  exact e.symm.trans (Matrix.det_one)

theorem massLaw {K : Matrix ι ι ℂ} (hn : ∀ x, 0 ≤ mass K x) : Law (mass K) := by
  refine ⟨hn, ?_⟩
  simpa only [Complex.re_sum, Complex.one_re, mass] using congrArg Complex.re (det_sum K)

theorem det_noise (K : Matrix ι ι ℂ) (d : ℝ) (x : ι → Bool) :
    (pattern (noisy d K) x).det =
      ∑ b, (iid ι (bit d) b : ℂ) * (pattern K (toggle b x)).det := by
  let g := fun i (b : Bool) => (bit d b : ℂ) • row K i (Bool.xor b (x i))
  have h : (fun i => ∑ b, g i b) = pattern (noisy d K) x := by
    funext i j
    change (∑ b, g i b) j = row (noisy d K) i (x i) j
    rw [Fintype.sum_bool]
    unfold g
    cases x i <;> simp [bit, row, noisy, Matrix.smul_apply] <;> ring
  let D := (Matrix.detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap
  have e := D.map_sum (α := fun _ => Bool) g
  rw [h] at e
  refine e.trans (sum_congr rfl fun b _ => ?_)
  unfold iid
  rw [Complex.ofReal_prod]
  exact D.map_smul_univ (fun i => (bit d (b i) : ℂ)) (pattern K (toggle b x))

theorem mass_noise (K : Matrix ι ι ℂ) (d : ℝ) :
    mass (noisy d K) = channel d (mass K) := by
  funext x
  simp [mass, det_noise, channel, mix, Complex.mul_re]

theorem determinant_bound {K : Matrix ι ι ℂ} {d q : ℝ} (hn : ∀ x, 0 ≤ mass K x)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hq : 0 < q) (hne : q ≠ 1) :
    H q (mass (noisy d K)) - H q (mass K) ∈ Set.Icc 0 (Fintype.card ι * H q (bit d)) := by
  rw [mass_noise]
  exact bitFlip (massLaw hn) hd hq hne

#print axioms det_sum
#print axioms det_noise
#print axioms mass_noise
#print axioms determinant_bound
end Flip

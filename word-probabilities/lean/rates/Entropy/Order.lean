import Entropy.Dilation
import Entropy.Main

/-! Dependence of the normalized Rényi entropy on its order, uniformly over finite windows. -/
noncomputable section
namespace Entropy
open Finset Flip Filter Topology
open Matrix hiding row
open scoped ComplexOrder

section general
variable {α : Type*} [Fintype α] {p : α → ℝ}

lemma S_eq (p : α → ℝ) : S p = ∑ x, p x * -Real.log (p x) :=
  sum_congr rfl fun x _ => by rw [Real.negMulLog]; ring

lemma Z_exp (hp : ∀ x, 0 < p x) (q : ℝ) :
    Z q p = ∑ x, p x * Real.exp ((1 - q) * -Real.log (p x)) := by
  refine sum_congr rfl fun x _ => ?_
  rw [Real.rpow_def_of_pos (hp x)]
  nth_rw 2 [← Real.exp_log (hp x)]
  rw [← Real.exp_add]; ring_nf

lemma jensen (h : Law p) (hp : ∀ x, 0 < p x) (q : ℝ) : (1 - q) * S p ≤ Real.log (Z q p) := by
  rw [Real.le_log_iff_exp_le (h.Zpos q), Z_exp hp]
  set m := (1 - q) * S p
  have : ∑ x, p x * (Real.exp m * ((1 - q) * -Real.log (p x) - m + 1)) = Real.exp m := by
    have e : ∑ x, p x * (Real.exp m * ((1 - q) * -Real.log (p x) - m + 1)) =
        Real.exp m * ((1 - q) * (∑ x, p x * -Real.log (p x)) + (1 - m) * ∑ x, p x) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [e, h.mass, ← S_eq]; ring
  rw [← this]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp x).le
  calc _ ≤ Real.exp m * Real.exp ((1 - q) * -Real.log (p x) - m) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

lemma S_le_half (h : Law p) (hp : ∀ x, 0 < p x) : S p ≤ H (1/2) p := by
  have := jensen h hp (1/2)
  have e' : H (1/2) p = 2 * Real.log (Z (1/2) p) := by unfold H; ring
  rw [e']; linarith

/-- Orders above one half give at most the entropy of order one half. -/
lemma H_le_half (h : Law p) (hp : ∀ x, 0 < p x) {q : ℝ} (hq : 1/2 < q) (h1 : q ≠ 1) :
    H q p ≤ H (1/2) p := by
  rcases h1.lt_or_gt with l | l
  · have t0 : 0 < 1 - q := by linarith
    have r1 : 1 ≤ 1 / (2 * (1 - q)) := by rw [le_div_iff₀ (by linarith)]; linarith
    have j := Real.rpow_arith_mean_le_arith_mean_rpow univ p (fun x => p x ^ (q - 1))
      (fun x _ => (hp x).le) h.mass (fun x _ => Real.rpow_nonneg (hp x).le _) r1
    have a : ∑ x, p x * p x ^ (q - 1) = Z q p := sum_congr rfl fun x _ => by
      rw [← Real.rpow_one_add' (hp x).le (by linarith)]; ring_nf
    have b : ∑ x, p x * (p x ^ (q - 1)) ^ (1 / (2 * (1 - q))) = Z (1/2) p :=
      sum_congr rfl fun x _ => by
        rw [← Real.rpow_mul (hp x).le]
        have : (q - 1) * (1 / (2 * (1 - q))) = -(1/2) := by field_simp; ring
        rw [this, ← Real.rpow_one_add' (hp x).le (by norm_num)]; norm_num
    rw [a, b] at j
    have := Real.log_le_log (Real.rpow_pos_of_pos (h.Zpos q) _) j
    rw [Real.log_rpow (h.Zpos q)] at this
    have e : H q p = 2 * (1 / (2 * (1 - q)) * Real.log (Z q p)) := by unfold H; field_simp
    have e' : H (1/2) p = 2 * Real.log (Z (1/2) p) := by unfold H; ring
    rw [e, e']; linarith
  · refine le_trans ?_ (S_le_half h hp)
    have := jensen h hp q
    unfold H
    rw [div_le_iff_of_neg (by linarith)]; linarith

lemma law_le_one (h : Law p) (x : α) : p x ≤ 1 := by
  rw [← h.mass]; exact single_le_sum (fun y _ => h.nn y) (mem_univ x)

lemma Z_anti (h : Law p) {q r : ℝ} (hq : 0 < q) (hr : q ≤ r) : Z r p ≤ Z q p :=
  sum_le_sum fun x _ => Real.rpow_le_rpow_of_exponent_ge' (h.nn x) (law_le_one h x) hq.le hr

lemma Z_power (h : Law p) [Nonempty α] {q r : ℝ} (hq : 0 < q) (hr : q ≤ r) :
    Real.log (Z q p) ≤ Real.log (Fintype.card α) +
      q / r * (Real.log (Z r p) - Real.log (Fintype.card α)) := by
  have hr0 : 0 < r := hq.trans_le hr
  set M : ℝ := (Fintype.card α : ℝ)
  have hM : 0 < M := by simp only [M]; exact_mod_cast Fintype.card_pos (α := α)
  have j := Real.rpow_arith_mean_le_arith_mean_rpow univ (fun _ : α => 1 / M) (fun x => p x ^ q)
    (fun x _ => by positivity) (by simp [M]) (fun x _ => Real.rpow_nonneg (h.nn x) _)
    (show 1 ≤ r / q by rwa [one_le_div hq])
  have a : ∑ x, 1 / M * p x ^ q = Z q p / M := by rw [← mul_sum, Z]; ring
  have b : ∑ x, 1 / M * (p x ^ q) ^ (r / q) = Z r p / M := by
    rw [← mul_sum, one_div_mul_eq_div]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [← Real.rpow_mul (h.nn x), mul_div_cancel₀ _ hq.ne']
  rw [a, b] at j
  have zq := h.Zpos q
  have := Real.log_le_log (Real.rpow_pos_of_pos (div_pos zq hM) _) j
  rw [Real.log_rpow (div_pos zq hM), Real.log_div zq.ne' hM.ne',
    Real.log_div (h.Zpos r).ne' hM.ne'] at this
  have := mul_le_mul_of_nonneg_left this (show 0 ≤ q / r by positivity)
  have e : q / r * (r / q * (Real.log (Z q p) - Real.log M)) = Real.log (Z q p) - Real.log M := by
    field_simp
  linarith

end general

section words
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : (ι → Bool) → ℝ}

lemma logZ_bound (h : Law p) {q : ℝ} (hq : 0 < q) :
    |Real.log (Z q p)| ≤ |1 - q| * (Fintype.card ι * Real.log 2) := by
  by_cases h1 : q = 1
  · have : Z q p = 1 := by simp only [Z, h1, Real.rpow_one]; exact h.mass
    rw [this]; simp [h1]
  · have r := (ren_good hq h1).range ι p h
    have e : Real.log (Z q p) = (1 - q) * H q p := by
      unfold H; field_simp [sub_ne_zero.mpr (Ne.symm h1)]
    rw [e, abs_mul, abs_of_nonneg (show 0 ≤ H q p from r.1)]
    exact mul_le_mul_of_nonneg_left r.2 (abs_nonneg _)

/-- Change of the log power sum, for two orders q ≤ r. -/
lemma logZ_change (h : Law p) {q r : ℝ} (hq : 0 < q) (hr : q ≤ r) :
    |Real.log (Z q p) - Real.log (Z r p)| ≤
      Fintype.card ι * ((1 - q / r) * (1 + |1 - r|) * Real.log 2) := by
  have hr0 : 0 < r := hq.trans_le hr
  have a := Real.log_le_log (h.Zpos r) (Z_anti h hq hr)
  have b := Z_power h hq hr
  have c : Real.log (Fintype.card (ι → Bool)) = Fintype.card ι * Real.log 2 := by
    simp [Real.log_pow]
  rw [c] at b
  have d := (abs_le.mp (logZ_bound h hr0)).1
  have t : 0 ≤ 1 - q / r := sub_nonneg.mpr ((div_le_one hr0).mpr hr)
  rw [abs_of_nonneg (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (show Fintype.card ι * Real.log 2 - Real.log (Z r p) ≤
    (1 + |1 - r|) * (Fintype.card ι * Real.log 2) by linarith) t]

/-- Large orders against the min-entropy. -/
lemma top_change (h : Law p) {q : ℝ} (hq : 1 < q) :
    |H q p - minH p| ≤ Fintype.card ι * (Real.log 2 * (q - 1)⁻¹) := by
  have pk := peak_pos h
  have t : 0 < q - 1 := by linarith
  have up : Z q p ≤ peak p ^ (q - 1) := by
    calc _ ≤ ∑ x, p x * peak p ^ (q - 1) := sum_le_sum fun x _ => by
          have : p x ^ q = p x * p x ^ (q - 1) := by
            rw [← Real.rpow_one_add' (h.nn x) (by linarith)]; ring_nf
          rw [this]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (h.nn x) (le_peak p x) t.le) (h.nn x)
      _ = _ := by rw [← sum_mul, h.mass, one_mul]
  have lo : peak p ^ q ≤ Z q p := by
    obtain ⟨x, hx⟩ := attains p
    rw [hx]
    exact single_le_sum (f := fun x => p x ^ q) (fun y _ => Real.rpow_nonneg (h.nn y) _) (mem_univ x)
  have up := Real.log_le_log (h.Zpos q) up
  have lo := Real.log_le_log (Real.rpow_pos_of_pos pk q) lo
  rw [Real.log_rpow pk] at up lo
  have r := (mini_good.range ι p h).2
  change -Real.log (peak p) ≤ _ at r
  have e : H q p - minH p = (-Real.log (Z q p) + (q - 1) * Real.log (peak p)) * (q - 1)⁻¹ := by
    unfold H minH
    rw [← neg_sub q 1, div_neg]; field_simp; ring
  rw [e, abs_mul, abs_of_pos (inv_pos.mpr t), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (inv_pos.mpr t).le <;> nlinarith

/-! ### Flipping one bit of a noisy word -/
lemma iid_update {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (b : ι → Bool) (i : ι) (c : Bool) :
    iid ι (bit d) (Function.update b i c) ≤ (1 - d) / d * iid ι (bit d) b := by
  unfold iid
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j => bit d (b j)) (mem_univ i),
    Function.update_self, ← mul_assoc]
  have : ∏ j ∈ univ.erase i, bit d (Function.update b i c j) = ∏ j ∈ univ.erase i, bit d (b j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this]
  have nn : ∀ b, 0 < bit d b := fun b => by cases b <;> simp [bit] <;> linarith
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun j _ => (nn _).le)
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  cases c <;> cases b i <;> simp only [bit, Bool.false_eq_true, ↓reduceIte] <;> nlinarith

lemma channel_update {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (h : Law p) (x : ι → Bool) (i : ι)
    (c : Bool) : channel d p (Function.update x i c) ≤ (1 - d) / d * channel d p x := by
  have R : 1 ≤ (1 - d) / d := by rw [one_le_div hd]; linarith
  have nn := (channelLaw h (d := d) ⟨hd.le, by linarith⟩).nn x
  by_cases e : c = x i
  · rw [e, Function.update_eq_self]; nlinarith
  have hc : c = !x i := by revert e; cases c <;> cases x i <;> simp
  let f : (ι → Bool) → ι → Bool := fun b => Function.update b i (!b i)
  have hf : Function.Involutive f := fun b => by simp [f]
  have t (b) : toggle (f b) (Function.update x i c) = toggle b x := by
    funext j
    change Bool.xor (f b j) (Function.update x i c j) = Bool.xor (b j) (x j)
    by_cases q : j = i
    · subst q; simp [f, hc]
    · simp [f, q]
  unfold channel mix
  rw [← Equiv.sum_comp hf.toPerm, mul_sum]
  refine sum_le_sum fun b _ => ?_
  change iid ι (bit d) (f b) * p (toggle (f b) _) ≤ _
  rw [t, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (iid_update hd hd' b i _) (h.nn _)

end words

/-! ### Order one -/
lemma Contr.noisy {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ} (h : Contr K) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1/2) : Contr (Flip.noisy d K) := by
  have a : (0 : ℂ) ≤ d := by exact_mod_cast hd
  have b : (0 : ℂ) ≤ 1 - 2 * d := by
    have : (0 : ℝ) ≤ 1 - 2 * d := by linarith
    exact_mod_cast this
  refine ⟨(PosSemidef.one.smul a).add (h.pos.smul b), ?_⟩
  have e : 1 - Flip.noisy d K = (d : ℂ) • 1 + (1 - 2 * d : ℂ) • (1 - K) := by
    unfold Flip.noisy; module
  rw [e]
  exact (PosSemidef.one.smul a).add (h.co.smul b)

lemma noisy_one {N : ℕ} {K : Matrix (Fin N) (Fin N) ℂ} (h : Contr K) {d : ℝ} (hd : 0 < d)
    (hd' : d < 1/2) {q : ℝ} (h1 : q ≠ 1) :
    |H q (mass (Flip.noisy d K)) - S (mass (Flip.noisy d K))| ≤
      N * (|q - 1| * Real.log ((1 - d) / d) ^ 2 / 2) := by
  set r := mass (Flip.noisy d K)
  have pos : ∀ x, 0 < r x := h.mass_pos hd hd'.le
  have law : Law r := (h.noisy hd.le hd'.le).law
  have R : 1 ≤ (1 - d) / d := by rw [one_le_div hd]; linarith
  have R0 : 0 < (1 - d) / d := by linarith
  have up (x i c) : r (Function.update x i c) ≤ (1 - d) / d * r x := by
    simp only [r, mass_noise]; exact channel_update hd hd' h.law x i c
  have lip : Lip (Real.log ((1 - d) / d)) fun x => -Real.log (r x) := by
    intro x i c
    have a := Real.log_le_log (pos _) (up x i c)
    have b := Real.log_le_log (pos _) (up (Function.update x i c) i (x i))
    rw [Function.update_idem, Function.update_eq_self] at b
    rw [Real.log_mul R0.ne' (pos _).ne'] at a b
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have m := (h.noisy hd.le hd'.le).moment (Real.log_nonneg R) lip (1 - q)
  rw [← Z_exp pos, ← S_eq] at m
  have m := Real.log_le_log (law.Zpos q) m
  rw [Real.log_exp] at m
  have j := jensen law pos q
  have t : 1 - q ≠ 0 := sub_ne_zero.mpr h1.symm
  have e : H q r - S r = (Real.log (Z q r) - (1 - q) * S r) / (1 - q) := by unfold H; field_simp
  rw [e, abs_div, abs_of_nonneg (by linarith), div_le_iff₀ (abs_pos.mpr t), abs_sub_comm q 1]
  change _ ≤ (1 - q) * S r + _ at m
  have e2 : N * (|1 - q| * Real.log ((1 - d) / d) ^ 2 / 2) * |1 - q| =
      N * ((1 - q) ^ 2 * Real.log ((1 - d) / d) ^ 2 / 2) := by rw [← sq_abs (1 - q)]; ring
  rw [e2]; linarith

lemma half_bit {s : ℝ} (hs : 0 < s) (hs' : s < 1/2) : H (1/2) (bit (s^2)) ≤ 2 * s := by
  have l : 0 < 1 - s ^ 2 := by nlinarith
  have e : Z (1/2) (bit (s^2)) = s + √(1 - s^2) := by
    rw [Z, Fintype.sum_bool]
    simp only [bit, Bool.false_eq_true, ↓reduceIte, ← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le]
  have r : √(1 - s^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have p : 0 < s + √(1 - s^2) := by positivity
  have := Real.log_le_sub_one_of_pos p
  have e' : H (1/2) (bit (s^2)) = 2 * Real.log (Z (1/2) (bit (s^2))) := by unfold H; ring
  rw [e', e]; linarith

/-- The modulus at order one. -/
def modulus (s : ℝ) : ℝ := 2 * s * (1 + Real.log (1 / s) ^ 2)

lemma one_change_fin {N : ℕ} {K : Matrix (Fin N) (Fin N) ℂ} (h : Contr K) {q : ℝ} (h1 : q ≠ 1)
    (hq : |q - 1| < 1/2) : |H q (mass K) - S (mass K)| ≤ N * modulus |q - 1| := by
  set s := |q - 1| with hs
  have s0 : 0 < s := abs_pos.mpr (sub_ne_zero.mpr h1)
  have q2 : 1/2 < q := by linarith [(abs_lt.mp hq).1]
  have d0 : 0 < s ^ 2 := by positivity
  have d1 : s ^ 2 < 1/2 := by nlinarith
  have bp : ∀ b, 0 < bit (s^2) b := fun b => by
    cases b
    · change 0 < 1 - s ^ 2; linarith
    · exact d0
  have bl : Law (bit (s^2)) := bitLaw ⟨d0.le, by linarith⟩
  have n1 := bitFlip h.law (d := s^2) ⟨d0.le, by linarith⟩ (by linarith) h1
  have n2 := bitFlip_one h.law (d := s^2) ⟨d0.le, by linarith⟩
  rw [← mass_noise, Fintype.card_fin] at n1 n2
  have hb := half_bit s0 hq
  have N0 : (0:ℝ) ≤ N := by positivity
  have b1 := mul_le_mul_of_nonneg_left ((H_le_half bl bp q2 h1).trans hb) N0
  have b2 := mul_le_mul_of_nonneg_left ((S_le_half bl bp).trans hb) N0
  have m := noisy_one h d0 d1 h1
  rw [← hs] at m
  have L0 : 0 ≤ Real.log ((1 - s^2) / s^2) := Real.log_nonneg (by rw [one_le_div d0]; linarith)
  have L1 : Real.log ((1 - s^2) / s^2) ≤ 2 * Real.log (1 / s) := by
    have : 2 * Real.log (1 / s) = Real.log (1 / s ^ 2) := by
      rw [← _root_.one_div_pow, Real.log_pow]; norm_num
    rw [this]
    exact Real.log_le_log (div_pos (by linarith) d0)
      (div_le_div_of_nonneg_right (by linarith) d0.le)
  have L2 : Real.log ((1 - s^2) / s^2) ^ 2 ≤ (2 * Real.log (1 / s)) ^ 2 := pow_le_pow_left₀ L0 L1 2
  have m' : (N:ℝ) * (s * Real.log ((1 - s^2) / s^2) ^ 2 / 2) ≤ N * (2 * s * Real.log (1 / s) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ N0
    nlinarith
  have m := abs_le.mp (m.trans m')
  have e : (N:ℝ) * modulus s = N * (2 * s) + N * (2 * s * Real.log (1 / s) ^ 2) := by
    unfold modulus; ring
  rw [e]
  exact abs_le.mpr ⟨by linarith [m.1, n1.1, n1.2, n2.1, n2.2], by linarith [m.2, n1.1, n1.2, n2.1, n2.2]⟩

/-- Estimate (4): the entropies of order q and one, for every finite determinantal law. -/
theorem one_change {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ} (h : Contr K) {q : ℝ}
    (h1 : q ≠ 1) (hq : |q - 1| < 1/2) :
    |H q (mass K) - S (mass K)| ≤ Fintype.card ι * modulus |q - 1| := by
  let e := Fintype.equivFin ι
  let L := K.submatrix e.symm e.symm
  have eL : K = L.submatrix e e := by ext i j; simp [L]
  have f : (fun y : Fin (Fintype.card ι) → Bool => mass K fun i => y (e i)) = mass L := by
    funext y; conv_lhs => rw [eL]
    exact mass_reindex e L y
  have q0 : 0 < q := by linarith [(abs_lt.mp hq).1]
  have a := (ren_good q0 h1).reindex ι _ e (mass K)
  have b := shan_reindex e (mass K)
  rw [f] at a b
  change H q (mass L) = H q (mass K) at a
  rw [← a, ← b]
  exact one_change_fin (h.sub e.symm.injective) h1 hq

end Entropy
#print axioms Entropy.one_change

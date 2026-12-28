import Entropy.Functional
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Grid cubes in a finite set of lattice sites, and the common entropy limit for a
    translation-invariant positive contraction with square-summable entries. -/
noncomputable section
namespace Entropy
open Finset Flip Filter Topology
open Matrix hiding row
open scoped ComplexOrder
open Rate (Shift overlap tail)
variable {k : ℕ}

/-- Matrix of the kernel c(i-j) on a finite set. -/
def toep (c : Shift k → ℂ) (F : Finset (Shift k)) : Matrix F F ℂ := of fun i j => c (i.1 - j.1)

def tile (m : ℕ) (t : Shift k) : Finset (Shift k) :=
  Fintype.piFinset fun j => Ico ((m:ℤ) * t j) (m * t j + m)
def cube (k m : ℕ) : Finset (Shift k) := tile m 0
def cell (m : ℕ) (x : Shift k) : Shift k := fun j => x j / m

lemma mem_tile {m : ℕ} (hm : 0 < m) {t x : Shift k} : x ∈ tile m t ↔ cell m x = t := by
  have h (a b : ℤ) : a ∈ Ico ((m:ℤ) * b) (m * b + m) ↔ a / m = b := by
    have hm' : (0:ℤ) < m := by exact_mod_cast hm
    rw [mem_Ico, Int.ediv_eq_iff_of_pos hm']
    constructor <;> intro ⟨p, q⟩ <;> constructor <;> linarith
  simp only [tile, Fintype.mem_piFinset, h, cell, funext_iff]

lemma card_tile (m : ℕ) (t : Shift k) : #(tile m t) = m ^ k := by
  simp [tile, Fintype.card_piFinset]

lemma count_one (m : ℕ) (a u : ℤ) :
    (#{x ∈ Ico a (a+m) | x - u ∈ Ico a (a+m)} : ℝ) = max ((m:ℝ) - |(u:ℝ)|) 0 := by
  have e : {x ∈ Ico a (a+m) | x - u ∈ Ico a (a+m)} = Ico (max a (a+u)) (min (a+m) (a+m+u)) := by
    ext x; simp only [mem_filter, mem_Ico, max_le_iff, lt_min_iff]
    constructor <;> intro h <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
  rw [e, Int.card_Ico]
  have f : ((min (a+m) (a+m+u) - max a (a+u)).toNat : ℤ) = max ((m:ℤ) - |u|) 0 := by
    rw [Int.toNat_eq_max]
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have g := congrArg (Int.cast : ℤ → ℝ) f
  push_cast at g
  exact_mod_cast g

lemma count_stay {m : ℕ} (hm : 0 < m) (t u : Shift k) :
    (#{x ∈ tile m t | x - u ∈ tile m t} : ℝ) = m ^ k * overlap m u := by
  have e : {x ∈ tile m t | x - u ∈ tile m t} = Fintype.piFinset fun j =>
      {x ∈ Ico ((m:ℤ) * t j) (m * t j + m) | x - u j ∈ Ico ((m:ℤ) * t j) (m * t j + m)} := by
    ext x
    simp only [tile, mem_filter, Fintype.mem_piFinset, Pi.sub_apply, forall_and]
  rw [e, Fintype.card_piFinset, Nat.cast_prod]
  simp only [count_one]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have p : (m:ℝ) ^ k = ∏ _j : Fin k, (m:ℝ) := by simp
  rw [overlap, p, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [mul_max_of_nonneg _ _ hm'.le, mul_zero, mul_sub, mul_one, mul_div_cancel₀ _ hm'.ne']

lemma overlap_le (m : ℕ) (u : Shift k) : overlap m u ≤ 1 :=
  prod_le_one₀ (fun _ _ => le_max_right _ _)
    fun j _ => max_le (sub_le_self _ (by positivity)) zero_le_one

variable {w : Shift k → ℝ}

lemma tail_nonneg (h : ∀ u, 0 ≤ w u) (m : ℕ) : 0 ≤ tail w m :=
  tsum_nonneg fun u => mul_nonneg (h u) (sub_nonneg.mpr (overlap_le m u))

/-- Total weight leaving one cube. -/
lemma escape {m : ℕ} (hm : 0 < m) (t : Shift k) (hw : Summable w) (h : ∀ u, 0 ≤ w u) :
    ∑ x ∈ tile m t, ∑' u, (if x - u ∈ tile m t then 0 else w u) = m ^ k * tail w m := by
  have hs (x : Shift k) : Summable fun u => if x - u ∈ tile m t then 0 else w u := by
    refine hw.of_nonneg_of_le (fun u => ?_) (fun u => ?_) <;> split_ifs <;> simp [h]
  rw [← Summable.tsum_finsetSum fun x _ => hs x, tail, ← tsum_mul_left]
  refine tsum_congr fun u => ?_
  have c := card_filter_add_card_filter_not (s := tile m t) (fun x => x - u ∈ tile m t)
  have c' := congrArg (Nat.cast : ℕ → ℝ) c
  rw [Nat.cast_add, count_stay hm, card_tile] at c'
  push_cast at c'
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  linear_combination w u * c'

/-- Sum over a finite set of sites is at most the sum over all shifts. -/
lemma row_le {g : Shift k → ℝ} (hg : Summable g) (h : ∀ u, 0 ≤ g u) (F : Finset (Shift k))
    (i : Shift k) : ∑ j : F, g (i - j.1) ≤ ∑' u, g u := by
  rw [← (Equiv.subLeft i).tsum_eq g, sum_coe_sort F fun j => g (i - j)]
  exact ((Equiv.subLeft i).summable_iff.mpr hg).sum_le_tsum F fun j _ => h _

section partition
variable (F : Finset (Shift k)) (m : ℕ)

def full (x : Shift k) : Prop := tile m (cell m x) ⊆ F
instance : DecidablePred (full F m) := fun x => inferInstanceAs (Decidable (tile m (cell m x) ⊆ F))

def tag (x : F) : Shift k ⊕ Shift k := if full F m x.1 then .inl (cell m x.1) else .inr x.1
abbrev Tags := {y // y ∈ univ.image (tag F m)}
def tagged (x : F) : Tags F m := ⟨tag F m x, mem_image_of_mem _ (mem_univ x)⟩

variable {F m}

lemma tagged_eq {x y : F} : tagged F m x = tagged F m y ↔ tag F m x = tag F m y := Subtype.ext_iff

lemma fibre_full {c : Tags F m} {x : F} (hx : tagged F m x = c) (h : full F m x.1) (y : F) :
    tagged F m y = c ↔ cell m y.1 = cell m x.1 := by
  rw [← hx, tagged_eq]
  unfold tag
  rw [if_pos h]
  constructor
  · intro e
    split_ifs at e with hy
    exact Sum.inl.inj e
  · intro e
    have : full F m y.1 := by unfold full; rw [e]; exact h
    rw [if_pos this, e]

lemma fibre_left {c : Tags F m} {x : F} (hx : tagged F m x = c) (h : ¬full F m x.1) (y : F) :
    tagged F m y = c ↔ y = x := by
  constructor
  · rw [← hx, tagged_eq]
    unfold tag
    rw [if_neg h]
    intro e
    split_ifs at e with hy
    exact Subtype.ext (Sum.inr.inj e)
  · rintro rfl; exact hx

/-- A full fibre is a tile. -/
def fibreTile (hm : 0 < m) {c : Tags F m} {x : F} (hx : tagged F m x = c) (h : full F m x.1) :
    {y : F // tagged F m y = c} ≃ tile m (cell m x.1) where
  toFun y := ⟨y.1.1, (mem_tile hm).mpr ((fibre_full hx h y.1).mp y.2)⟩
  invFun z := ⟨⟨z.1, h z.2⟩, (fibre_full hx h _).mpr ((mem_tile hm).mp z.2)⟩
  left_inv y := rfl
  right_inv z := rfl

def tileCube (m : ℕ) (t : Shift k) : tile m t ≃ cube k m where
  toFun y := ⟨fun j => y.1 j - m * t j, by
    have := Fintype.mem_piFinset.mp y.2
    refine Fintype.mem_piFinset.mpr fun j => ?_
    have := mem_Ico.mp (this j)
    refine mem_Ico.mpr ⟨?_, ?_⟩ <;> simp only [Pi.zero_apply] <;> linarith [this.1, this.2]⟩
  invFun y := ⟨fun j => y.1 j + m * t j, by
    have := Fintype.mem_piFinset.mp y.2
    refine Fintype.mem_piFinset.mpr fun j => ?_
    have := mem_Ico.mp (this j)
    simp only [Pi.zero_apply] at this
    refine mem_Ico.mpr ⟨?_, ?_⟩ <;> linarith [this.1, this.2]⟩
  left_inv y := by ext j; simp
  right_inv y := by ext j; simp

end partition

/-- Entropy of the bits on a finite set of sites. -/
def ent (G : Func) (c : Shift k → ℂ) (F : Finset (Shift k)) : ℝ := G F (mass (toep c F))

lemma Basic.shift {G : Func} (g : Basic G) {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (K : Matrix ι ι ℂ) (L : Matrix κ κ ℂ)
    (h : ∀ i j, K i j = L (e i) (e j)) : G ι (mass K) = G κ (mass L) := by
  have : K = L.submatrix e e := by ext i j; exact h i j
  rw [← g.reindex ι κ e, this]
  congr 1
  funext y
  exact mass_reindex e L y

/-- Entropy of the block law differs from the cube rate only on leftover sites. -/
theorem block_entropy {G : Func} (g : Basic G) {c : Shift k → ℂ}
    (hc : ∀ F, Contr (toep c F)) (F : Finset (Shift k)) {m : ℕ} (hm : 0 < m) :
    |G F (mass (blocked (tagged F m) (toep c F))) - #F * (ent G c (cube k m) / m ^ k)| ≤
      #{x ∈ F | ¬full F m x} * Real.log 2 := by
  set B := ent G c (cube k m) / m ^ k with hB
  have hmk : (0:ℝ) < m ^ k := by positivity
  have hBr : B ∈ Set.Icc 0 (Real.log 2) := by
    have := g.range (cube k m) _ (hc _).law
    rw [Fintype.card_coe, cube, card_tile] at this
    refine ⟨div_nonneg this.1 hmk.le, (div_le_iff₀ hmk).mpr ?_⟩
    have := this.2
    push_cast at this
    rw [mul_comm]; exact this
  let P (z : Tags F m) := G _ (mass ((toep c F).submatrix
    (Subtype.val : {i // tagged F m i = z} → F) Subtype.val))
  have e1 : G F (mass (blocked (tagged F m) (toep c F))) = ∑ z, P z := by
    rw [blocked_mass _ (hc F).pos.isHermitian]
    exact g.prod _ _ _ _ fun z => ((hc F).sub Subtype.val_injective).law
  have e2 : (#F : ℝ) * B = ∑ z, ∑ _i : {i // tagged F m i = z}, B := by
    rw [Fintype.sum_fiberwise (tagged F m) (fun _ => B)]
    simp
  have e3 : (#{x ∈ F | ¬full F m x} : ℝ) * Real.log 2 =
      ∑ z, ∑ i : {i // tagged F m i = z}, if full F m i.1.1 then 0 else Real.log 2 := by
    rw [Fintype.sum_fiberwise (tagged F m) (fun i : F => if full F m i.1 then 0 else Real.log 2),
      sum_coe_sort F fun i => if full F m i then 0 else Real.log 2, sum_ite, sum_const_zero,
      zero_add, sum_const, nsmul_eq_mul]
  rw [e1, e2, e3, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  obtain ⟨x, -, hx⟩ := mem_image.mp z.2
  have hx : tagged F m x = z := Subtype.ext hx
  by_cases h : full F m x.1
  · have e4 : P z = ent G c (cube k m) := by
      refine g.shift ((fibreTile hm hx h).trans (tileCube m _)) _ _ fun i j => ?_
      change c (i.1.1 - j.1.1) = c _
      congr 1; funext l
      simp [fibreTile, tileCube]
    have e5 : Fintype.card {i // tagged F m i = z} = m ^ k := by
      rw [Fintype.card_congr (fibreTile hm hx h), Fintype.card_coe, card_tile]
    rw [e4, sum_const, card_univ, e5, nsmul_eq_mul, hB]
    push_cast
    rw [mul_div_cancel₀ _ hmk.ne', sub_self, abs_zero]
    exact sum_nonneg fun i _ => by split_ifs <;> simp [l2]
  · letI : Unique {i // tagged F m i = z} :=
      ⟨⟨⟨x, hx⟩⟩, fun y => Subtype.ext ((fibre_left hx h y.1).mp y.2)⟩
    have r := g.range {i // tagged F m i = z} _ ((hc F).sub Subtype.val_injective).law
    rw [Fintype.card_unique, Nat.cast_one, one_mul] at r
    rw [Fintype.sum_unique, Fintype.sum_unique]
    have : ¬full F m (default : {i // tagged F m i = z}).1.1 := h
    rw [if_neg this]
    exact abs_le.mpr ⟨by linarith [r.1, hBr.2], by linarith [r.2, hBr.1]⟩

/-- Squared weight cut by the partition. -/
theorem block_energy (c : Shift k → ℂ) (hs : Summable fun u => ‖c u‖ ^ 2)
    (F : Finset (Shift k)) {m : ℕ} (hm : 0 < m) :
    ∑ i, ∑ j, ‖toep c F i j - blocked (tagged F m) (toep c F) i j‖ ^ 2 ≤
      #F * tail (fun u => ‖c u‖ ^ 2) m + #{x ∈ F | ¬full F m x} * ∑' u, ‖c u‖ ^ 2 := by
  set w := fun u => ‖c u‖ ^ 2 with hw
  have w0 : ∀ u, 0 ≤ w u := fun u => by positivity
  set V := ∑' u, w u
  have V0 : 0 ≤ V := tsum_nonneg w0
  have T0 := tail_nonneg w0 m
  let s (i : F) := ∑ j, ‖toep c F i j - blocked (tagged F m) (toep c F) i j‖ ^ 2
  have t (i j : F) : ‖toep c F i j - blocked (tagged F m) (toep c F) i j‖ ^ 2 =
      if tagged F m i = tagged F m j then 0 else w (i.1 - j.1) := by
    simp only [blocked, of_apply]
    split_ifs <;> simp [hw, toep]
  have sV (i : F) : s i ≤ V := by
    refine le_trans (sum_le_sum fun j _ => ?_) (row_le hs w0 F i.1)
    rw [t]; split_ifs
    · exact w0 _
    · exact le_rfl
  have e2 : (#F : ℝ) * tail w m + #{x ∈ F | ¬full F m x} * V =
      ∑ z, ∑ i : {i // tagged F m i = z}, (tail w m + if full F m i.1.1 then 0 else V) := by
    rw [Fintype.sum_fiberwise (tagged F m)
      (fun i : F => tail w m + if full F m i.1 then 0 else V), sum_add_distrib,
      sum_coe_sort F fun i => if full F m i then 0 else V, sum_ite, sum_const_zero,
      zero_add, sum_const, nsmul_eq_mul]
    simp
  have e1 : ∑ i, s i = ∑ z, ∑ i : {i // tagged F m i = z}, s i.1 :=
    (Fintype.sum_fiberwise (tagged F m) s).symm
  change ∑ i, s i ≤ _
  rw [e1, e2]
  refine sum_le_sum fun z _ => ?_
  obtain ⟨x, -, hx⟩ := mem_image.mp z.2
  have hx : tagged F m x = z := Subtype.ext hx
  by_cases h : full F m x.1
  · set T := tile m (cell m x.1)
    let S (y : Shift k) := ∑' u, (if y - u ∈ T then 0 else w u)
    have a1 : ∑ i : {i // tagged F m i = z}, s i.1 ≤ ∑ i : {i // tagged F m i = z}, S i.1.1 := by
      refine sum_le_sum fun i _ => ?_
      have hg0 : ∀ u, 0 ≤ (if i.1.1 - u ∈ T then 0 else w u) := fun u => by
        split_ifs <;> simp [w0]
      refine le_trans (sum_le_sum fun j _ => ?_) (row_le (g := fun u =>
        if i.1.1 - u ∈ T then 0 else w u) (hs.of_nonneg_of_le hg0 fun u => ?_) hg0 F i.1.1)
      · rw [t]
        have : i.1.1 - (i.1.1 - j.1) ∈ T ↔ tagged F m i.1 = tagged F m j := by
          rw [sub_sub_cancel, mem_tile hm, ← fibre_full hx h j, i.2, eq_comm]
        simp only [this]; exact le_rfl
      · split_ifs
        · exact w0 _
        · exact le_rfl
    have a2 : ∑ i : {i // tagged F m i = z}, S i.1.1 = ∑ y ∈ T, S y := by
      rw [← sum_coe_sort T S]
      exact Fintype.sum_equiv (fibreTile hm hx h) _ _ fun i => rfl
    have a3 : ∑ i : {i // tagged F m i = z}, tail w m = m ^ k * tail w m := by
      rw [sum_const, card_univ, Fintype.card_congr (fibreTile hm hx h), Fintype.card_coe,
        card_tile, nsmul_eq_mul]
      push_cast; rfl
    refine a1.trans (a2.trans_le ((escape hm _ hs w0).trans_le (a3.symm.trans_le ?_)))
    refine sum_le_sum fun i _ => le_add_of_nonneg_right ?_
    split_ifs <;> simp [V0]
  · refine sum_le_sum fun i _ => ?_
    have : i.1 = x := (fibre_left hx h i.1).mp i.2
    rw [this, if_neg h]
    linarith [sV x]

/-- One finite set against one cube. -/
theorem finite_rate {G : Func} {n : ℝ → ℝ} {C : ℝ} (g : Good G n C) {c : Shift k → ℂ}
    (hc : ∀ F, Contr (toep c F)) (hs : Summable fun u => ‖c u‖ ^ 2) {F : Finset (Shift k)}
    (hF : F.Nonempty) {m : ℕ} (hm : 0 < m) {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) :
    |ent G c F / #F - ent G c (cube k m) / m ^ k| ≤
      n d + C * ((1-2*d)^2 / (2*d^2)) * tail (fun u => ‖c u‖ ^ 2) m +
      (#{x ∈ F | ¬full F m x} : ℝ) / #F *
        (C * ((1-2*d)^2 / (2*d^2)) * (∑' u, ‖c u‖ ^ 2) + Real.log 2) := by
  have hN : (0:ℝ) < #F := by exact_mod_cast hF.card_pos
  have a := g.cut (tagged F m) (hc F) hd hd'
  have b := block_entropy g.toBasic hc F hm
  have e := block_energy c hs F hm
  have sl : 0 ≤ (1-2*d)^2 / (2*d^2) := by positivity
  have e' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e sl) g.cost
  rw [Fintype.card_coe] at a
  have t := (abs_sub_le (ent G c F) _ (#F * (ent G c (cube k m) / m ^ k))).trans (add_le_add a b)
  have r : ent G c F / #F - ent G c (cube k m) / m ^ k =
      (ent G c F - #F * (ent G c (cube k m) / m ^ k)) / #F := by
    rw [sub_div, mul_div_cancel_left₀ _ hN.ne']
  rw [r, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  refine t.trans ((add_le_add (add_le_add le_rfl e') le_rfl).trans (le_of_eq ?_))
  field_simp
  ring

/-- Boundary fractions vanish. The usual two-sided form is in `Folner.of_symmDiff`. -/
def Folner (F : ℕ → Finset (Shift k)) : Prop :=
  ∀ u, Tendsto (fun n => (#{x ∈ F n | x + u ∉ F n} : ℝ) / #(F n)) atTop (𝓝 0)

lemma Folner.leftover {F : ℕ → Finset (Shift k)} (h : Folner F) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n => (#{x ∈ F n | ¬full (F n) m x} : ℝ) / #(F n)) atTop (𝓝 0) := by
  refine Rate.leftover_zero F _ (Fintype.piFinset fun _ => Ioo (-(m:ℤ)) m) (fun u _ => h u) ?_
  intro n x hx
  obtain ⟨hx, hf⟩ := mem_filter.mp hx
  obtain ⟨y, hy, hy'⟩ := not_subset.mp hf
  refine ⟨hx, y - x, Fintype.mem_piFinset.mpr fun j => ?_, by simpa using hy'⟩
  have a := mem_Ico.mp (Fintype.mem_piFinset.mp hy j)
  have b := mem_Ico.mp (Fintype.mem_piFinset.mp ((mem_tile hm).mpr rfl : x ∈ tile m (cell m x)) j)
  simp only [Pi.sub_apply, mem_Ioo]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

lemma cube_nonempty (i : ℕ) : (cube k (i+1)).Nonempty := by
  rw [← card_pos, cube, card_tile]; positivity

lemma cube_folner : Folner fun i => cube k (i+1) := by
  intro u
  have e (i : ℕ) : (#{x ∈ cube k (i+1) | x + u ∉ cube k (i+1)} : ℝ) / #(cube k (i+1)) =
      1 - overlap (i+1) (-u) := by
    have p : (0:ℝ) < ((i+1:ℕ):ℝ) ^ k := by positivity
    have a := card_filter_add_card_filter_not (s := cube k (i+1)) (fun x => x + u ∈ cube k (i+1))
    have b := count_stay (Nat.succ_pos i) (0 : Shift k) (-u)
    simp only [sub_neg_eq_add] at b
    have a' := congrArg (Nat.cast : ℕ → ℝ) a
    rw [Nat.cast_add, cube, b, card_tile] at a'
    rw [cube, card_tile, div_eq_iff (by positivity)]
    push_cast at a' ⊢
    linarith
  simp only [e]
  have := ((Rate.overlap_one (-u)).comp (tendsto_add_atTop_nat 1)).const_sub 1
  simpa using this

/-- Existence of the limit, with one constant for all sequences and an explicit cube bound. -/
theorem limit {G : Func} {n : ℝ → ℝ} {C : ℝ} (g : Good G n C) {c : Shift k → ℂ}
    (hc : ∀ F, Contr (toep c F)) (hs : Summable fun u => ‖c u‖ ^ 2) :
    ∃! L : ℝ, (∀ F : ℕ → Finset (Shift k), (∀ i, (F i).Nonempty) → Folner F →
        Tendsto (fun i => ent G c (F i) / #(F i)) atTop (𝓝 L)) ∧
      ∀ d : ℝ, 0 < d → d < 1/2 → ∀ m : ℕ, 0 < m → |L - ent G c (cube k m) / m ^ k| ≤
        n d + C * ((1-2*d)^2 / (2*d^2)) * tail (fun u => ‖c u‖ ^ 2) m := by
  have w0 : ∀ u, 0 ≤ ‖c u‖ ^ 2 := fun u => by positivity
  let B (m : ℕ) := ent G c (cube k m) / m ^ k
  have tr (F : ℕ → Finset (Shift k)) (h1 : ∀ i, (F i).Nonempty) (h2 : Folner F) :
      Rate.Tracks n (fun d => C * ((1-2*d)^2 / (2*d^2))) (tail fun u => ‖c u‖ ^ 2) B
        (fun i => ent G c (F i) / #(F i)) := by
    intro d hd hd' m hm η hη
    have ht := (h2.leftover hm).mul_const
      (C * ((1-2*d)^2 / (2*d^2)) * (∑' u, ‖c u‖ ^ 2) + Real.log 2)
    rw [zero_mul] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hη)] with i hi
    exact (finite_rate g hc hs (h1 i) hm hd hd').trans (add_le_add le_rfl hi.le)
  obtain ⟨L, ⟨_, ha, hb⟩, _⟩ := Rate.common_limit g.small (Rate.tail_zero hs w0) (tr _ cube_nonempty cube_folner)
  exact ⟨L, ⟨fun F h1 h2 => ha _ (tr F h1 h2), hb⟩,
    fun L' h => tendsto_nhds_unique (h.1 _ cube_nonempty cube_folner) (ha _ (tr _ cube_nonempty cube_folner))⟩

end Entropy

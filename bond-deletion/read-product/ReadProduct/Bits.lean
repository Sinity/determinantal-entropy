import ReadProduct.Face
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring

/-!
# Weighted independent bits

A bit vector is the finite set of its true coordinates. The product formula
is polynomial in the raw biases, including at the boundary. We factor out
the product of the biases only when differentiating on a positive box.

The active set `s` need not contain every coordinate. This lets one apply
the face test to a single block without a bound on the total weight of
all tests in the problem.

The derivative factorization follows Lemma (D) of *The cost of deleting
bonds in planar percolation*. The extreme-face argument and this Lean
formalization were developed with OpenAI Codex under Sinity's direction.
-/

noncomputable section

namespace ReadProduct
open Finset

variable {ι : Type} [DecidableEq ι]

/-- Probability of the pattern `t ⊆ s` under independent biases `p` on `s`. -/
def bitMass (s t : Finset ι) (p : ι → ℝ) : ℝ :=
  ∏ j ∈ s, if j ∈ t then p j else 1 - p j

/-- Average over the subsets of `s`, with all other bits absent. -/
def bitAverage (s : Finset ι) (f : Finset ι → ℝ) (p : ι → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, bitMass s t p * f t

/-- Independent-bit extension on an active set, after taking real powers. -/
def weightedBits (s : Finset ι) (f : Finset ι → ℝ) (w x : ι → ℝ) : ℝ :=
  bitAverage s f (fun j => x j ^ w j)

/-- Independent-bit extension with biases `x j ^ w j` on the full cube. -/
def bitExtension [Fintype ι] (f : Finset ι → ℝ) (w : ι → ℝ) : (ι → ℝ) → ℝ :=
  weightedBits univ f w

variable {s t : Finset ι} {i : ι} {f g : Finset ι → ℝ} {p q w x y : ι → ℝ}

section Average

@[simp] theorem bitAverage_empty (f : Finset ι → ℝ) (p : ι → ℝ) :
    bitAverage ∅ f p = f ∅ := by
  simp [bitAverage, bitMass]

theorem bitAverage_congr (f : Finset ι → ℝ) (h : ∀ j ∈ s, p j = q j) :
    bitAverage s f p = bitAverage s f q := by
  refine sum_congr rfl fun t _ => congrArg (· * f t) ?_
  exact prod_congr rfl fun j hj => by rw [h j hj]

/-- Condition on one fresh bit. -/
theorem bitAverage_insert (hi : i ∉ s) (f : Finset ι → ℝ) (p : ι → ℝ) :
    bitAverage (insert i s) f p =
      (1 - p i) * bitAverage s f p + p i * bitAverage s (fun t => f (insert i t)) p := by
  unfold bitAverage
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have hit : i ∉ t := fun h => hi (mem_powerset.mp ht h)
    simp only [bitMass, prod_insert hi, ite_eq_right hit, mul_assoc]
  · refine sum_congr rfl fun t _ => ?_
    simp only [bitMass, prod_insert hi, ite_eq_left (mem_insert_self i t), mul_assoc]
    have he : ∀ j ∈ s, (if j ∈ insert i t then p j else 1 - p j) =
        (if j ∈ t then p j else 1 - p j) := by
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp [mem_insert, hji]
    rw [prod_congr rfl he]

@[simp] theorem bitAverage_const (s : Finset ι) (c : ℝ) (p : ι → ℝ) :
    bitAverage s (fun _ => c) p = c := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [bitAverage_insert hi (fun _ => c) p, ih, sub_mul, one_mul, sub_add_cancel]

theorem bitMass_nonneg (s t : Finset ι) (hp : p ∈ Set.Icc (0 : ι → ℝ) 1) :
    0 ≤ bitMass s t p := by
  refine prod_nonneg fun j _ => ?_
  split
  · exact hp.1 j
  · exact sub_nonneg.mpr (hp.2 j)

theorem bitMass_sum (s : Finset ι) (p : ι → ℝ) :
    ∑ t ∈ s.powerset, bitMass s t p = 1 := by
  simpa only [bitAverage, mul_one] using bitAverage_const s 1 p

theorem bitAverage_mono (s : Finset ι) (hp : p ∈ Set.Icc (0 : ι → ℝ) 1)
    (h : ∀ t, f t ≤ g t) : bitAverage s f p ≤ bitAverage s g p :=
  sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (bitMass_nonneg s t hp)

/-- Independent averages factor over a disjoint partition of the bits. -/
theorem bitAverage_union (hst : Disjoint s t) (f : Finset ι → ℝ) (p : ι → ℝ) :
    bitAverage (s ∪ t) f p =
      bitAverage s (fun u => bitAverage t (fun v => f (u ∪ v)) p) p := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hit, hst'⟩ := disjoint_insert_left.mp hst
    have hut : i ∉ s ∪ t := by simp [hi, hit]
    rw [insert_union, bitAverage_insert hut, bitAverage_insert hi, ih hst', ih hst']
    simp only [insert_union]

/-- Deterministic inputs recover the original test, including empty sets. -/
theorem bitAverage_vertex (s t : Finset ι) (f : Finset ι → ℝ) :
    bitAverage s f (fun j => if j ∈ t then 1 else 0) = f (s ∩ t) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih =>
    rw [bitAverage_insert hi]
    by_cases hit : i ∈ t
    · simp [hit, ih, insert_inter_of_mem hit]
    · simp [hit, ih, insert_inter_of_notMem hit]

end Average

/-- Increasing the biases increases the expectation of an increasing test. -/
theorem bitAverage_mono_bias (s : Finset ι) (hf : Monotone f)
    (hp : p ∈ Set.Icc (0 : ι → ℝ) 1) (hq : q ∈ Set.Icc (0 : ι → ℝ) 1) (hpq : p ≤ q) :
    bitAverage s f p ≤ bitAverage s f q := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih =>
    rw [bitAverage_insert hi, bitAverage_insert hi]
    have hfi : Monotone (fun u => f (insert i u)) :=
      fun _ _ h => hf (insert_subset_insert i h)
    refine le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (ih hf) (sub_nonneg.mpr (hp.2 i)))
      (mul_le_mul_of_nonneg_left (ih hfi) (hp.1 i))) ?_
    have h := bitAverage_mono (f := f) (g := fun u => f (insert i u)) s hq
      (fun u => hf (subset_insert i u))
    apply sub_nonneg.mp
    convert mul_nonneg (sub_nonneg.mpr (hpq i)) (sub_nonneg.mpr h) using 1
    ring

/-- The extension is continuous even at biases 0 and 1. -/
theorem continuous_weightedBits (s : Finset ι) (f : Finset ι → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) : Continuous (weightedBits s f w) := by
  unfold weightedBits bitAverage bitMass
  refine continuous_finsetSum _ fun t _ => Continuous.mul ?_ continuous_const
  refine continuous_finsetProd _ fun j hj => ?_
  have h : Continuous (fun x : ι → ℝ => x j ^ w j) :=
    (continuous_apply j).rpow_const (fun _ => Or.inr (hw j hj))
  by_cases hjt : j ∈ t
  · simp only [ite_eq_left hjt]
    exact h
  · simp only [ite_eq_right hjt]
    exact continuous_const.sub h

theorem continuousOn_bitExtension [Fintype ι] (f : Finset ι → ℝ)
    (hw : ∀ j, 0 < w j) :
    ContinuousOn (bitExtension f w) (Set.Icc (0 : ι → ℝ) 1) :=
  (continuous_weightedBits univ f (fun j _ => (hw j).le)).continuousOn

/-- Positive exponents ensure that zero coordinates stay zero. -/
theorem bitExtension_vertex [Fintype ι] (f : Finset ι → ℝ)
    (hw : ∀ j, 0 < w j) (t : Finset ι) :
    bitExtension f w (fun j => if j ∈ t then 1 else 0) = f t := by
  have h : (fun j => (if j ∈ t then (1 : ℝ) else 0) ^ w j) =
      fun j => if j ∈ t then (1 : ℝ) else 0 := by
    funext j
    by_cases hj : j ∈ t <;> simp [hj, Real.zero_rpow (hw j).ne']
  unfold bitExtension weightedBits
  rw [h, bitAverage_vertex, univ_inter]

section Derivative

/-- Product of the active biases. -/
def bitProduct (s : Finset ι) (w x : ι → ℝ) : ℝ :=
  ∏ j ∈ s, x j ^ w j

/-- Normalized difference between forcing bit `i` on and forcing it off.
The product ranges over the absent bits other than `i`. -/
def bitDelta (s : Finset ι) (f : Finset ι → ℝ) (w : ι → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  ∑ t ∈ (s.erase i).powerset, (f (insert i t) - f t) *
    ∏ j ∈ s.erase i \ t, ((x j ^ w j)⁻¹ - 1)

/-- Factor out the all-ones probability without dividing by any failure
probability. In particular, a bias of one is allowed. -/
theorem bitMass_factor (s t : Finset ι) (w : ι → ℝ) (hx : ∀ j, 0 < x j) :
    bitMass s t (fun j => x j ^ w j) = bitProduct s w x *
      ∏ j ∈ s \ t, ((x j ^ w j)⁻¹ - 1) := by
  unfold bitMass bitProduct
  rw [sdiff_eq_filter, prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ t
  · simp [hj]
  · have hpos := Real.rpow_pos_of_pos (hx j) (w j)
    simp [hj, mul_sub, hpos.ne']

theorem weightedBits_difference (s : Finset ι) (f : Finset ι → ℝ) (w : ι → ℝ)
    (i : ι) (hx : ∀ j, 0 < x j) :
    weightedBits (s.erase i) (fun t => f (insert i t)) w x -
      weightedBits (s.erase i) f w x = bitProduct (s.erase i) w x * bitDelta s f w i x := by
  unfold weightedBits bitAverage bitDelta
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [bitMass_factor _ _ _ hx]
  ring

theorem weightedBits_update_of_notMem (hi : i ∉ s) (f : Finset ι → ℝ) (w x : ι → ℝ)
    (z : ℝ) : weightedBits s f w (Function.update x i z) = weightedBits s f w x := by
  refine bitAverage_congr _ fun j hj => ?_
  have hji : j ≠ i := fun e => hi (e ▸ hj)
  rw [Function.update_of_ne hji]

/-- Affine dependence on a single *bias*, for arbitrary values of the
other coordinates. No positivity is needed for this identity. -/
theorem weightedBits_update (hi : i ∈ s) (f : Finset ι → ℝ) (w x : ι → ℝ) (z : ℝ) :
    weightedBits s f w (Function.update x i z) = weightedBits (s.erase i) f w x +
      z ^ w i * (weightedBits (s.erase i) (fun t => f (insert i t)) w x -
        weightedBits (s.erase i) f w x) := by
  have h : ∀ g : Finset ι → ℝ, weightedBits (s.erase i) g w (Function.update x i z) =
      weightedBits (s.erase i) g w x :=
    fun g => weightedBits_update_of_notMem (notMem_erase i s) g w x z
  have hsplit := bitAverage_insert (notMem_erase i s) f
    (fun j => Function.update x i z j ^ w j)
  rw [insert_erase hi, Function.update_self] at hsplit
  unfold weightedBits at h ⊢
  rw [hsplit, h, h]
  ring

/-- Two-sided partial derivative, including on upper faces of the cube. -/
theorem hasDerivAt_weightedBits (hi : i ∈ s) (f : Finset ι → ℝ) (w : ι → ℝ)
    (hx : ∀ j, 0 < x j) :
    HasDerivAt (fun r : ℝ => weightedBits s f w (Function.update x i (x i + r)))
      (w i * (bitProduct s w x / x i) * bitDelta s f w i x) 0 := by
  simp_rw [weightedBits_update hi, weightedBits_difference s f w i hx]
  have hid : HasDerivAt (fun r : ℝ => x i + r) 1 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_add (x i)
  have hp := hid.rpow_const (p := w i) (Or.inl (by simpa using (hx i).ne'))
  refine ((hp.mul_const (bitProduct (s.erase i) w x * bitDelta s f w i x)).const_add
    (weightedBits (s.erase i) f w x)).congr_deriv ?_
  rw [add_zero, Real.rpow_sub_one (hx i).ne']
  unfold bitProduct
  rw [← mul_prod_erase s (fun j => x j ^ w j) hi]
  ring

end Derivative

section Bounds

variable {a b : ι → ℝ}

private theorem odds_nonneg {z u : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hu : 0 ≤ u) :
    0 ≤ (z ^ u)⁻¹ - 1 :=
  sub_nonneg.mpr ((one_le_inv₀ (Real.rpow_pos_of_pos hz u)).mpr
    (Real.rpow_le_one hz.le hz1 hu))

theorem bitDelta_nonneg (i : ι) (hf : Monotone f) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hx : ∀ j, 0 < x j) (hx1 : x ≤ 1) : 0 ≤ bitDelta s f w i x := by
  refine sum_nonneg fun t _ => mul_nonneg (sub_nonneg.mpr (hf (subset_insert i t))) ?_
  exact prod_nonneg fun j hj => odds_nonneg (hx j) (hx1 j)
    (hw j (mem_of_mem_erase (mem_sdiff.mp hj).1))

theorem antitoneOn_bitDelta (i : ι) (hf : Monotone f) (hw : ∀ j ∈ s, 0 ≤ w j)
    (ha : ∀ j, 0 < a j) (hb : b ≤ 1) : AntitoneOn (bitDelta s f w i) (Set.Icc a b) := by
  intro x hx y hy hxy
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_
    (sub_nonneg.mpr (hf (subset_insert i t)))
  apply prod_le_prod₀
  · intro j hj
    exact odds_nonneg ((ha j).trans_le (hy.1 j)) ((hy.2 j).trans (hb j))
      (hw j (mem_of_mem_erase (mem_sdiff.mp hj).1))
  · intro j hj
    have hxj := (ha j).trans_le (hx.1 j)
    exact (sub_le_sub_iff_right (1 : ℝ)).mpr (inv_anti₀ (Real.rpow_pos_of_pos hxj (w j))
      (Real.rpow_le_rpow hxj.le (hxy j) (hw j (mem_of_mem_erase (mem_sdiff.mp hj).1))))

omit [DecidableEq ι]

theorem bitProduct_pos (s : Finset ι) (w : ι → ℝ) (hx : ∀ j, 0 < x j) :
    0 < bitProduct s w x :=
  prod_pos fun j _ => Real.rpow_pos_of_pos (hx j) (w j)

theorem bitProduct_mono (hw : ∀ j ∈ s, 0 ≤ w j)
    (hx : ∀ j, 0 < x j) (hxy : x ≤ y) : bitProduct s w x ≤ bitProduct s w y :=
  prod_le_prod₀ (fun j _ => (Real.rpow_pos_of_pos (hx j) (w j)).le)
    (fun j hj => Real.rpow_le_rpow (hx j).le (hxy j) (hw j hj))

/-- Scaling by a factor at least one increases the product by at most
that factor, since the total degree on the active set is at most one. -/
theorem bitProduct_le_scale (hw : ∀ j ∈ s, 0 ≤ w j) (hs : ∑ j ∈ s, w j ≤ 1)
    (ha : ∀ j, 0 < a j) (hx : ∀ j, 0 < x j) {r : ℝ} (hr : 1 ≤ r)
    (hxa : ∀ j, x j ≤ r * a j) : bitProduct s w x ≤ r * bitProduct s w a := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  calc
    _ ≤ bitProduct s w (fun j => r * a j) := bitProduct_mono hw hx hxa
    _ = r ^ (∑ j ∈ s, w j) * bitProduct s w a := by
      unfold bitProduct
      rw [Real.rpow_sum_of_pos hr0, ← prod_mul_distrib]
      exact prod_congr rfl fun j _ => Real.mul_rpow hr0.le (ha j).le
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr hs)
      (bitProduct_pos s w ha).le

/-- A corner ratio bound for the upper face. -/
theorem bitProduct_ratio_le (hw : ∀ j ∈ s, 0 ≤ w j) (hs : ∑ j ∈ s, w j ≤ 1)
    (ha : ∀ j, 0 < a j) (hi : a i ≤ b i) (hmax : ∀ j, b j ≤ b i / a i * a j)
    (hx : x ∈ Set.Icc a b) :
    bitProduct s w x / b i ≤ bitProduct s w a / a i := by
  apply (div_le_iff₀ ((ha i).trans_le hi)).mpr
  calc
    _ ≤ b i / a i * bitProduct s w a :=
      bitProduct_le_scale hw hs ha (fun j => (ha j).trans_le (hx.1 j))
        ((one_le_div₀ (ha i)).mpr hi) (fun j => (hx.2 j).trans (hmax j))
    _ = _ := by ring

/-- A nontrivial positive box has a varying coordinate attaining the
largest ratio. No `Nonempty ι` assumption is needed. -/
theorem exists_max_ratio [Fintype ι] (ha : ∀ j, 0 < a j) (hab : a ≤ b) (hne : a ≠ b) :
    ∃ i, a i < b i ∧ ∀ j, b j ≤ b i / a i * a j := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  obtain ⟨i, _, hmax⟩ := univ.exists_max_image (fun j => b j / a j) ⟨k, mem_univ k⟩
  have hk' : 1 < b k / a k := (one_lt_div₀ (ha k)).mpr (lt_of_le_of_ne (hab k) hk)
  exact ⟨i, (one_lt_div₀ (ha i)).mp (hk'.trans_le (hmax k (mem_univ k))),
    fun j => (div_le_iff₀ (ha j)).mp (hmax j (mem_univ j))⟩

end Bounds

section Faces

variable [Fintype ι]

/-- On a box, freeze the scalar factor of the derivative at the lower
corner for a coordinate attaining the largest ratio. If the selected
coordinate is inactive, both the derivative and its bound vanish. -/
theorem faceTest_weightedBits (hf : Monotone f) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hs : ∑ j ∈ s, w j ≤ 1) : FaceTest (weightedBits s f w) := by
  intro a b ha hab hb hne
  obtain ⟨i, hi, hmax⟩ := exists_max_ratio ha hab hne
  by_cases his : i ∈ s
  · have hwi := hw i his
    have hc := mul_nonneg hwi (div_nonneg (bitProduct_pos s w ha).le (ha i).le)
    refine ⟨i, fun x => w i * (bitProduct s w a / a i) * bitDelta s f w i x,
      fun x => w i * (bitProduct s w x / x i) * bitDelta s f w i x, hi, ?_, ?_⟩
    · intro x hx y hy hxy
      exact mul_le_mul_of_nonneg_left (antitoneOn_bitDelta i hf hw ha hb hx hy hxy) hc
    · intro x hx
      have hxpos : ∀ j, 0 < x j := fun j => (ha j).trans_le (hx.1 j)
      have hd := bitDelta_nonneg i hf hw hxpos (hx.2.trans hb)
      refine ⟨hasDerivAt_weightedBits his f w hxpos, ?_, ?_⟩
      · intro h
        simp only [h]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (bitProduct_mono hw ha hx.1) (ha i).le) hwi) hd
      · intro h
        simp only [h]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (bitProduct_ratio_le hw hs ha hi.le hmax hx) hwi) hd
  · refine ⟨i, fun _ => 0, fun _ => 0, hi, fun _ _ _ _ _ => le_rfl, ?_⟩
    intro x _
    refine ⟨?_, fun _ => le_rfl, fun _ => le_rfl⟩
    simp_rw [weightedBits_update_of_notMem his]
    exact hasDerivAt_const _ _

/-- The weighted independent-bit extension satisfies the face criterion. -/
theorem faceTest_bitExtension (hf : Monotone f) (hw : ∀ j, 0 < w j)
    (hs : ∑ j, w j ≤ 1) : FaceTest (bitExtension f w) :=
  faceTest_weightedBits hf (fun j _ => (hw j).le) hs

end Faces

section Blocks

omit [DecidableEq ι] in
theorem pow_mem_cube (hw : ∀ j, 0 < w j) (hx : x ∈ Set.Icc (0 : ι → ℝ) 1) :
    (fun j => x j ^ w j) ∈ Set.Icc (0 : ι → ℝ) 1 :=
  ⟨fun j => Real.rpow_nonneg (hx.1 j) (w j),
   fun j => Real.rpow_le_one (hx.1 j) (hx.2 j) (hw j).le⟩

variable [Fintype ι]

theorem monotoneOn_bitExtension (hf : Monotone f) (hw : ∀ j, 0 < w j) :
    MonotoneOn (bitExtension f w) (Set.Icc (0 : ι → ℝ) 1) := by
  intro x hx y hy hxy
  exact bitAverage_mono_bias univ hf (pow_mem_cube hw hx) (pow_mem_cube hw hy)
    (fun j => Real.rpow_le_rpow (hx.1 j) (hxy j) (hw j).le)

/-- Average out the bits not reading the block, keeping `u` fixed on `s`. -/
def frozenTest (s : Finset ι) (f : Finset ι → ℝ) (q : ι → ℝ) (u : Finset ι) : ℝ :=
  bitAverage sᶜ (fun v => f (u ∪ v)) q

theorem monotone_frozenTest (s : Finset ι) (hf : Monotone f)
    (hq : q ∈ Set.Icc (0 : ι → ℝ) 1) : Monotone (frozenTest s f q) := by
  intro u v huv
  exact bitAverage_mono _ hq (fun t => hf (union_subset_union_left huv))

theorem bitAverage_piecewise (s : Finset ι) (f : Finset ι → ℝ) (p q : ι → ℝ) :
    bitAverage univ f (s.piecewise p q) = bitAverage s (frozenTest s f q) p := by
  rw [← union_compl s, bitAverage_union disjoint_compl_right]
  have h : (fun u => bitAverage sᶜ (fun v => f (u ∪ v)) (s.piecewise p q)) =
      frozenTest s f q := by
    funext u
    exact bitAverage_congr _ fun j hj => piecewise_eq_of_notMem _ _ _ (mem_compl.mp hj)
  rw [h]
  exact bitAverage_congr _ fun j hj => piecewise_eq_of_mem _ _ _ hj

/-- Freeze the nonreaders at `c` before taking powers. The result is a
weighted extension on the reader set in the original ambient space. -/
theorem bitExtension_piecewise (s : Finset ι) (f : Finset ι → ℝ) (w c : ι → ℝ) :
    (fun x => bitExtension f w (s.piecewise x c)) =
      weightedBits s (frozenTest s f (fun j => c j ^ w j)) w := by
  funext x
  have h : (fun j => s.piecewise x c j ^ w j) =
      s.piecewise (fun j => x j ^ w j) (fun j => c j ^ w j) := by
    funext j
    by_cases hj : j ∈ s <;> simp [hj]
  unfold bitExtension weightedBits
  rw [h, bitAverage_piecewise]

theorem continuousOn_bitExtension_piecewise (s : Finset ι) (f : Finset ι → ℝ)
    (hw : ∀ j, 0 < w j) (c : ι → ℝ) :
    ContinuousOn (fun x => bitExtension f w (s.piecewise x c)) (Set.Icc (0 : ι → ℝ) 1) := by
  rw [bitExtension_piecewise]
  exact (continuous_weightedBits s _ (fun j _ => (hw j).le)).continuousOn

/-- One block may be treated under its own weight budget, regardless of
the sum of the weights on the complement. -/
theorem faceTest_bitExtension_piecewise (hf : Monotone f) (hw : ∀ j, 0 < w j)
    (hs : ∑ j ∈ s, w j ≤ 1) {c : ι → ℝ} (hc : c ∈ Set.Icc (0 : ι → ℝ) 1) :
    FaceTest (fun x => bitExtension f w (s.piecewise x c)) := by
  rw [bitExtension_piecewise]
  exact faceTest_weightedBits (monotone_frozenTest s hf (pow_mem_cube hw hc))
    (fun j _ => (hw j).le) hs

end Blocks

end ReadProduct

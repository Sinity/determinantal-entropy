import Density30.Moments
import WindowLaw

/-! # From window weights to a process, for every range

This is `WindowLaw` of the public repository with the number `k` of free sites between
independent windows as a parameter. The statements about reading masks do not mention the range
and are used from there. A mask uses `none` for a free site and `some b` for a prescribed bit. -/

open MeasureTheory
open Renewal (mom ones translate mem_ones mem_translate)
open HardCoreTransfer (readWindow)
open HardCoreTransfer.WindowLaw (readWindow_eq readWindow_congr readWindow_add readWindow_change
  readWindow_translate label cylinder cylinder_split cylinder_disjoint fill fill_at restrict_fill
  cylinder_restrict fill_preimage fill_preimage_self)

namespace Density30

/-- Window weights of a stationary `k`-dependent hard-core law. -/
structure WindowLaw (k : ℕ) (W : List (Option Bool) → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ W a
  empty : W [] = 1
  left : ∀ a, W (none :: a) = W a
  right : ∀ a, W (a ++ [none]) = W a
  split : ∀ a b, W (a ++ none :: b) = W (a ++ some false :: b) + W (a ++ some true :: b)
  exclusion : W [some true, some true] = 0
  gap : ∀ a b, W (a ++ List.replicate k none ++ b) = W a * W b

namespace WindowLaw

def lower (S : Finset ℤ) : ℤ := (Insert.insert 0 S).min' (by simp)
def upper (S : Finset ℤ) : ℤ := (Insert.insert 0 S).max' (by simp)

theorem bounds {S : Finset ℤ} {i : ℤ} (hi : i ∈ S) : lower S ≤ i ∧ i ≤ upper S :=
  ⟨Finset.min'_le _ i (Finset.mem_insert_of_mem hi),
   Finset.le_max' _ i (Finset.mem_insert_of_mem hi)⟩

/-- Weight of the cylinder that fixes `x` on a finite set. -/
noncomputable def weight (W : List (Option Bool) → ℝ) (S : Finset ℤ) (x : ℤ → Bool) : ℝ :=
  W (readWindow (label S x) (lower S) (upper S - lower S + 1).toNat)

theorem weight_congr {W : List (Option Bool) → ℝ} {S : Finset ℤ} {x y : ℤ → Bool}
    (e : ∀ i ∈ S, x i = y i) : weight W S x = weight W S y := by
  have he : label S x = label S y := by
    funext i
    by_cases hi : i ∈ S
    · simp [label, hi, e i hi]
    · simp [label, hi]
  rw [weight, weight, he]

variable {k : ℕ} {W : List (Option Bool) → ℝ} (h : WindowLaw k W)
include h

theorem weight_nonneg (S : Finset ℤ) (x : ℤ → Bool) : 0 ≤ weight W S x := h.nonneg _

theorem weight_eq (S : Finset ℤ) (x : ℤ → Bool) (l : ℤ) (n : ℕ)
    (c : ∀ i ∈ S, l ≤ i ∧ i < l + n) : weight W S x = W (readWindow (label S x) l n) := by
  apply readWindow_eq h.left h.right
  · intro i hi
    have := bounds (S := S) (i := i) (by simpa [label] using hi)
    omega
  · intro i hi
    exact c i (by simpa [label] using hi)

theorem weight_empty (x : ℤ → Bool) : weight W ∅ x = 1 := by
  rw [h.weight_eq _ _ 0 0 (by simp), readWindow, h.empty]

/-- Completing one more site partitions the original weight. -/
theorem weight_split {S : Finset ℤ} {i : ℤ} (hi : i ∉ S) (x : ℤ → Bool) :
    weight W S x = weight W (Insert.insert i S) (Function.update x i false) +
      weight W (Insert.insert i S) (Function.update x i true) := by
  let l := lower (Insert.insert i S)
  let m := (i-l).toNat
  let n := (upper (Insert.insert i S) - i).toNat
  have bi := bounds (Finset.mem_insert_self i S)
  have cut : l + (m : ℤ) = i := by unfold m l; omega
  have c : ∀ j ∈ Insert.insert i S, l ≤ j ∧ j < l + ↑(m + (n+1)) := by
    intro j hj
    have bj := bounds hj
    unfold m n l
    omega
  have e (b : Bool) : weight W (Insert.insert i S) (Function.update x i b) =
      W (readWindow (label S x) l m ++ some b :: readWindow (label S x) (i+1) n) := by
    rw [h.weight_eq _ _ _ _ c]
    have eq : ∀ j, j ≠ i →
        label (Insert.insert i S) (Function.update x i b) j = label S x j := by
      intro j hj
      simp [label, hj]
    rw [readWindow_change eq m n cut]
    simp [label]
  rw [e, e, ← h.split, h.weight_eq S x l (m + (n+1))
    (fun j hj => c j (Finset.mem_insert_of_mem hj)),
    readWindow_change (f := label S x) (g := label S x) (fun _ _ => rfl) m n cut]
  simp [label, hi]

omit h in
theorem read_free {f : ℤ → Option Bool} {l : ℤ} (n : ℕ)
    (e : ∀ i, l ≤ i → i < l + n → f i = none) : readWindow f l n = List.replicate n none := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [readWindow, e l (by omega) (by omega), ih fun i h1 h2 => e i (by omega) (by omega)]
    rfl

/-- A cut with `k` intervening free sites. Either side may be empty. -/
theorem weight_cut (A B : Finset ℤ) (x : ℤ → Bool) (c : ℤ)
    (ha : ∀ i ∈ A, i < c) (hb : ∀ i ∈ B, c + k ≤ i) :
    weight W (A ∪ B) x = weight W A x * weight W B x := by
  let l := lower (Insert.insert c A)
  let m := (c-l).toNat
  let n := (upper B - (c+k) + 1).toNat
  have cut : l + (m : ℤ) = c := by
    have := bounds (Finset.mem_insert_self c A)
    unfold m l
    omega
  have ca : ∀ i ∈ A, l ≤ i ∧ i < l + m := by
    intro i hi
    exact ⟨(bounds (Finset.mem_insert_of_mem (b := c) hi)).1, cut.symm ▸ ha i hi⟩
  have cb : ∀ i ∈ B, c+k ≤ i ∧ i < c+k + n := by
    intro i hi
    have := bounds hi
    exact ⟨hb i hi, by unfold n; omega⟩
  have cu : ∀ i ∈ A ∪ B, l ≤ i ∧ i < l + ↑(m + k + n) := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · have := ca i hi
      omega
    · have := cb i hi
      omega
  have ea : readWindow (label (A ∪ B) x) l m = readWindow (label A x) l m := by
    apply readWindow_congr
    intro i _ hi
    have : i ∉ B := fun hiB => by have := hb i hiB; omega
    simp [label, this]
  have eb : readWindow (label (A ∪ B) x) (c+k) n = readWindow (label B x) (c+k) n := by
    apply readWindow_congr
    intro i hi _
    have : i ∉ A := fun hiA => by have := ha i hiA; omega
    simp [label, this]
  have free : readWindow (label (A ∪ B) x) c k = List.replicate k none := by
    refine read_free k fun i h1 h2 => ?_
    have na : i ∉ A := fun hi => by have := ha i hi; omega
    have nb : i ∉ B := fun hi => by have := hb i hi; omega
    simp [label, na, nb]
  rw [h.weight_eq _ _ _ _ cu, h.weight_eq _ _ _ _ ca, h.weight_eq _ _ _ _ cb,
    readWindow_add, readWindow_add, show l + ((m + k : ℕ) : ℤ) = c + k by omega, cut, ea, eb, free,
    h.gap]

/-- The selected sites need not occur in two ordered blocks. Peel off all sites strictly before
the first change of colour. -/
theorem weight_union (A B : Finset ℤ) (x : ℤ → Bool)
    (far : ∀ a ∈ A, ∀ b ∈ B, (k : ℤ) < |a - b|) :
    weight W (A ∪ B) x = weight W A x * weight W B x := by
  suffices aux : ∀ r : ℕ, ∀ S T : Finset ℤ, S.card + T.card ≤ r →
      (∀ s ∈ S, ∀ t ∈ T, (k : ℤ) < |s - t|) →
      weight W (S ∪ T) x = weight W S x * weight W T x from
    aux _ A B le_rfl far
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    have peel (S T : Finset ℤ) (size : S.card + T.card ≤ r)
        (sep : ∀ s ∈ S, ∀ t ∈ T, (k : ℤ) < |s-t|)
        (s t : ℤ) (hs : s ∈ S) (ht : t ∈ T) (lt : s < t)
        (first : ∀ i ∈ T, t ≤ i) :
        weight W (S ∪ T) x = weight W S x * weight W T x := by
      let L := S.filter (· < t-k)
      let R := S.filter (t ≤ ·)
      have eq : S = L ∪ R := by
        ext i
        simp only [L, R, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hi
          have d := lt_abs.mp (sep i hi t ht)
          by_cases hlt : i < t-k
          · exact .inl ⟨hi, hlt⟩
          · exact .inr ⟨hi, by omega⟩
        · exact fun h => h.elim And.left And.left
      have hl : ∀ i ∈ L, i < t-k := fun _ hi => (Finset.mem_filter.mp hi).2
      have hr : ∀ i ∈ R, t-k+k ≤ i := by
        intro i hi
        have := (Finset.mem_filter.mp hi).2
        omega
      have hu : ∀ i ∈ R ∪ T, t-k+k ≤ i := by
        intro i hi
        rcases Finset.mem_union.mp hi with hi | hi
        · exact hr i hi
        · have := first i hi
          omega
      have sub : R ⊆ S := Finset.filter_subset _ _
      have smaller : R.card < S.card := by
        refine Finset.card_lt_card ⟨sub, fun bad => ?_⟩
        have := (Finset.mem_filter.mp (bad hs)).2
        omega
      have recut := ih (R.card + T.card) (by omega) R T le_rfl (fun i hi => sep i (sub hi))
      rw [eq, Finset.union_assoc, h.weight_cut _ _ _ _ hl hu, h.weight_cut _ _ _ _ hl hr, recut,
        mul_assoc]
    intro S T size sep
    by_cases hS : S = ∅
    · simp [hS, h.weight_empty]
    by_cases hT : T = ∅
    · simp [hT, h.weight_empty]
    have s := Finset.ne_empty_iff_nonempty.mp hS
    have t := Finset.ne_empty_iff_nonempty.mp hT
    have hs := S.min'_mem s
    have ht := T.min'_mem t
    rcases lt_trichotomy (S.min' s) (T.min' t) with lt | eq | gt
    · exact peel S T size sep _ _ hs ht lt (fun i hi => T.min'_le i hi)
    · have bad := sep _ hs _ ht
      simp [eq] at bad
      omega
    · rw [Finset.union_comm, mul_comm]
      apply peel T S (by omega) _ _ _ ht hs gt (fun i hi => S.min'_le i hi)
      intro i hi j hj
      rw [abs_sub_comm]
      exact sep j hj i hi

/-! ## The projective family -/

omit h in
/-- Finite measure given by the weights on `J`. -/
noncomputable def finiteLaw (W : List (Option Bool) → ℝ) (J : Finset ℤ) : Measure (J → Bool) :=
  Measure.sum fun y => ENNReal.ofReal (weight W J (fill J y)) • Measure.dirac y

omit h in
theorem finiteLaw_singleton (J : Finset ℤ) (y : J → Bool) :
    finiteLaw W J {y} = ENNReal.ofReal (weight W J (fill J y)) :=
  Measure.sum_smul_dirac_singleton (f := fun z => ENNReal.ofReal (weight W J (fill J z)))

theorem finiteLaw_apply {S J : Finset ℤ} (sub : S ⊆ J) (x : ℤ → Bool) :
    finiteLaw W J (fill J ⁻¹' cylinder S x) = ENNReal.ofReal (weight W S x) := by
  suffices aux : ∀ r : ℕ, ∀ T : Finset ℤ, T ⊆ J → J.card ≤ T.card + r → ∀ y : ℤ → Bool,
      finiteLaw W J (fill J ⁻¹' cylinder T y) = ENNReal.ofReal (weight W T y) from
    aux J.card S sub (by omega) x
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro T ht size y
    by_cases eq : T = J
    · subst T
      rw [fill_preimage_self, finiteLaw_singleton]
      exact congrArg ENNReal.ofReal (weight_congr fun i hi => fill_at _ i hi)
    have lt := Finset.ssubset_iff_subset_ne.mpr ⟨ht, eq⟩
    obtain ⟨i, hi, hsub⟩ := Finset.ssubset_iff.mp lt
    have card := Finset.card_lt_card lt
    have next := ih (r-1) (by omega) (Insert.insert i T) hsub
      (by rw [Finset.card_insert_of_notMem hi]; omega)
    rw [cylinder_split hi, Set.preimage_union, measure_union
      ((cylinder_disjoint T i y).preimage (fill J)) (Set.to_countable _).measurableSet,
      next, next, h.weight_split hi, ENNReal.ofReal_add (h.weight_nonneg _ _) (h.weight_nonneg _ _)]

theorem finiteLaw_probability (J : Finset ℤ) : IsProbabilityMeasure (finiteLaw W J) := by
  constructor
  have e := h.finiteLaw_apply (Finset.empty_subset J) (fun _ => false)
  simpa [HardCoreTransfer.WindowLaw.cylinder, h.weight_empty] using e

theorem finiteLaw_restrict {I J : Finset ℤ} (sub : J ⊆ I) :
    (finiteLaw W I).map (Finset.restrict₂ (π := fun _ => Bool) sub) = finiteLaw W J := by
  refine Measure.ext_of_singleton fun y => ?_
  have e := h.finiteLaw_apply sub (fill J y)
  rw [fill_preimage sub, restrict_fill] at e
  rw [Measure.map_apply (Finset.measurable_restrict₂ (X := fun _ : ℤ => Bool) sub)
    (measurableSet_singleton y), e, finiteLaw_singleton]

theorem projective : IsProjectiveMeasureFamily (α := fun _ : ℤ => Bool) (finiteLaw W) :=
  fun _ _ sub => (h.finiteLaw_restrict sub).symm

/-- Kolmogorov extension with the prescribed cylinder probabilities. -/
theorem exists_measure :
    ∃ μ : Measure (ℤ → Bool), IsProbabilityMeasure μ ∧ ∀ (S : Finset ℤ) (x : ℤ → Bool),
      μ (cylinder S x) = ENNReal.ofReal (weight W S x) := by
  have := h.finiteLaw_probability
  have lim := isProjectiveLimit_projectiveLimit h.projective
  refine ⟨projectiveLimit _ h.projective, inferInstance, fun S x => ?_⟩
  rw [cylinder_restrict, ← Measure.map_apply (Finset.measurable_restrict (X := fun _ : ℤ => Bool) S)
    (measurableSet_singleton _), lim S, ← fill_preimage_self, h.finiteLaw_apply (Finset.Subset.refl S)]

theorem weight_translate (t : ℤ) (S : Finset ℤ) (x : ℤ → Bool) :
    weight W (translate t S) x = weight W S (fun i => x (i+t)) := by
  let l := lower S
  let n := (upper S - l + 1).toNat
  have c : ∀ i ∈ S, l ≤ i ∧ i < l + n := by
    intro i hi
    have := bounds hi
    unfold n l
    omega
  have ck : ∀ i ∈ translate t S, l+t ≤ i ∧ i < l+t + n := by
    intro i hi
    have := c _ (mem_translate.mp hi)
    omega
  rw [h.weight_eq _ _ _ _ ck, h.weight_eq _ _ _ _ c]
  apply congrArg W
  exact readWindow_translate t (by intro j; simp [label]) l n

/-- Window weights are the weights of a stationary `k`-dependent hard-core law. -/
theorem exists_hardCore : ∃ μ : Measure (ℤ → Bool),
    HardCore k (fun i (x : ℤ → Bool) => x i) μ ∧ μ.real {x | x 0 = true} = W [some true] := by
  obtain ⟨μ, hμ, m⟩ := h.exists_measure
  have e (S : Finset ℤ) : mom (fun i (x : ℤ → Bool) => x i) μ S = weight W S fun _ => true := by
    unfold mom Measure.real
    exact (congrArg ENNReal.toReal (m S fun _ => true)).trans
      (ENNReal.toReal_ofReal (h.weight_nonneg _ _))
  refine ⟨μ, .of_mom measurable_pi_apply (fun t S => ?_) (fun i => ?_) (fun S T d => ?_), ?_⟩
  · rw [e, e, h.weight_translate]
  · have c : ∀ j ∈ ({i, i+1} : Finset ℤ), i ≤ j ∧ j < i + ↑(2 : ℕ) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      omega
    rw [e, h.weight_eq _ _ _ _ c]
    simp [readWindow, label, h.exclusion]
  · rw [e, e, e, h.weight_union _ _ _ d]
  · rw [← mom_zero (X := fun i (x : ℤ → Bool) => x i), e, h.weight_eq _ _ 0 1 (by simp)]
    simp [readWindow, label]

end WindowLaw
end Density30

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Renewal.Moments
import Renewal.Process
import WindowLawDefs
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Unbundled.Abs

/-! # From finite window weights to a two-sided hard-core law -/

namespace HardCoreTransfer

/-- The mask on the half-open interval starting at `l` with `n` sites. -/
def readWindow (f : Int → Option Bool) (l : Int) : Nat → List (Option Bool)
  | 0 => []
  | n+1 => f l :: readWindow f (l+1) n

namespace WindowLaw

variable {f g : Int → Option Bool} {l : Int} {n : Nat}

@[simp] theorem length_readWindow : (readWindow f l n).length = n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => simp only [readWindow, List.length_cons, ih]

theorem readWindow_get (k : Nat) (hk : k < n) :
    (readWindow f l n)[k]? = some (f (l + k)) := by
  induction n generalizing l k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [readWindow]
    | succ k =>
      rw [readWindow, List.getElem?_cons_succ, ih k (by omega)]
      congr 2
      omega

theorem readWindow_congr (e : ∀ i, l ≤ i → i < l + n → f i = g i) :
    readWindow f l n = readWindow g l n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [readWindow, readWindow, e l (by omega) (by omega), ih]
    exact fun i h₁ h₂ => e i (by omega) (by omega)

theorem readWindow_add (f : Int → Option Bool) (l : Int) (m n : Nat) :
    readWindow f l (m+n) = readWindow f l m ++ readWindow f (l+m) n := by
  induction m generalizing l with
  | zero => simp [readWindow]
  | succ m ih =>
    rw [Nat.succ_add, readWindow, readWindow.eq_2 f l m, List.cons_append, ih,
      show l + 1 + (m : Int) = l + (↑(m+1) : Int) by omega]

/-- Every prescribed bit is inside the given interval. -/
def Covers (f : Int → Option Bool) (l : Int) (n : Nat) : Prop :=
  ∀ i, f i ≠ none → l ≤ i ∧ i < l + n

section Padding
variable {α : Type} {W : List (Option Bool) → α}

theorem pad_left (left : ∀ a, W (none :: a) = W a) (c : Covers f l n) (m : Nat) :
    W (readWindow f (l-m) (m+n)) = W (readWindow f l n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : f (l - ↑(m+1)) = none := by
      apply Classical.byContradiction
      intro hn
      have := (c _ hn).1
      omega
    rw [Nat.succ_add, readWindow, e, left, show l - ↑(m+1) + 1 = l - m by omega, ih]

theorem pad_right (right : ∀ a, W (a ++ [none]) = W a) (c : Covers f l n) (m : Nat) :
    W (readWindow f l (n+m)) = W (readWindow f l n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : f (l + ↑(n+m)) = none := by
      apply Classical.byContradiction
      intro hn
      have := (c _ hn).2
      omega
    rw [← Nat.add_assoc, readWindow_add, readWindow.eq_2 _ _ 0, e, readWindow.eq_1, right, ih]

theorem pad (left : ∀ a, W (none :: a) = W a) (right : ∀ a, W (a ++ [none]) = W a)
    (c : Covers f l n) {a b : Int} (ha : a ≤ l) (hb : l + n ≤ b) :
    W (readWindow f l n) = W (readWindow f a (b-a).toNat) := by
  let m := (l-a).toNat
  let k := (b-(l+n)).toNat
  have hc : Covers f (l-m) (m+n) := by
    intro i hi
    have := c i hi
    omega
  rw [← pad_left left c m, ← pad_right right hc k,
    show l - m = a by unfold m; omega,
    show m + n + k = (b-a).toNat by unfold m k; omega]

theorem readWindow_eq (left : ∀ a, W (none :: a) = W a) (right : ∀ a, W (a ++ [none]) = W a)
    (c : Covers f l n) {a : Int} {m : Nat} (d : Covers f a m) :
    W (readWindow f l n) = W (readWindow f a m) := by
  let u := min l a
  let v := max (l + n) (a + m)
  exact (pad left right c (a := u) (b := v) (by unfold u; omega) (by unfold v; omega)).trans
    (pad left right d (a := u) (b := v) (by unfold u; omega) (by unfold v; omega)).symm

end Padding

theorem readWindow_change {i : Int} (e : ∀ j, j ≠ i → f j = g j)
    (m n : Nat) (hi : l + (m : Int) = i) :
    readWindow f l (m + (n+1)) =
      readWindow g l m ++ f i :: readWindow g (i+1) n := by
  rw [readWindow_add, hi, readWindow.eq_2]
  rw [readWindow_congr (f := f) (g := g) (l := l) (n := m)
        (fun j _ hj => e j (by omega)),
      readWindow_congr (f := f) (g := g) (l := i+1) (n := n)
        (fun j hj _ => e j (by omega))]

theorem readWindow_translate (k : Int) (e : ∀ j, f (j+k) = g j) (l : Int) (n : Nat) :
    readWindow f (l+k) n = readWindow g l n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [readWindow, readWindow, e, show l + k + 1 = l + 1 + k by omega, ih]

theorem readWindow_of_get {w : List (Option Bool)}
    (e : ∀ k : Nat, k < w.length → f (l+k) = w[k]?.join) :
    readWindow f l w.length = w := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < w.length
  · rw [readWindow_get k hk, e k hk, List.getElem?_eq_getElem hk]
    rfl
  · rw [List.getElem?_eq_none (by rw [length_readWindow]; omega),
      List.getElem?_eq_none (by omega)]

/-- The bits of `x` on `S`, with free sites everywhere else. -/
def label (S : Finset ℤ) (x : ℤ → Bool) (i : ℤ) : Option Bool :=
  if i ∈ S then some (x i) else none

end WindowLaw

/-- The mask starts at `l`, with site `l+k` determined by its zero-based entry
`k` exactly when that entry prescribes a bit. -/
def maskEvent (l : ℤ) (w : List (Option Bool)) : Set (ℤ → Bool) :=
  {y | ∀ (k : ℕ) (b : Bool), w[k]? = some (some b) → y (l+k) = b}

namespace WindowLaw

/-- A cylinder on an arbitrary finite selection of sites. -/
def cylinder (S : Finset ℤ) (x : ℤ → Bool) : Set (ℤ → Bool) :=
  {y | ∀ i ∈ S, y i = x i}

theorem mask_cylinder (l : ℤ) (w : List (Option Bool)) :
    ∃ (S : Finset ℤ) (x : ℤ → Bool),
      (∀ i ∈ S, l ≤ i ∧ i < l + w.length) ∧
      readWindow (label S x) l w.length = w ∧ maskEvent l w = cylinder S x := by
  let S := ((Finset.range w.length).filter (fun k => w[k]?.join ≠ none)).image
    (fun k : ℕ => l + k)
  let x := fun i : ℤ => w[(i-l).toNat]?.join.getD false
  have sites (i : ℤ) : i ∈ S ↔ ∃ k : ℕ, (k < w.length ∧ w[k]?.join ≠ none) ∧ l + k = i := by
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  have at_k (k : ℕ) : x (l+k) = w[k]?.join.getD false := by
    unfold x
    rw [show (l + (k : ℤ) - l).toNat = k by omega]
  refine ⟨S, x, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨k, ⟨hk, _⟩, rfl⟩ := (sites i).mp hi
    omega
  · apply readWindow_of_get
    intro k hk
    rw [label, at_k]
    by_cases h : w[k]?.join = none
    · have hnot : l + k ∉ S := by
        intro hin
        obtain ⟨j, ⟨_, hj⟩, e⟩ := (sites _).mp hin
        exact hj ((show j = k by omega).symm ▸ h)
      rw [ite_eq_right hnot, h]
    · rw [ite_eq_left ((sites _).mpr ⟨k, ⟨hk, h⟩, rfl⟩), Option.getD_of_ne_none h]
  · ext y
    constructor
    · intro hy i hi
      obtain ⟨k, ⟨_, h⟩, rfl⟩ := (sites i).mp hi
      rw [at_k]
      exact hy k _ (Option.join_eq_some_iff.mp (Option.getD_of_ne_none h false).symm)
    · intro hy k b hk
      have h := Option.join_eq_some_iff.mpr hk
      have hlen := (List.getElem?_eq_some_iff.mp hk).choose
      have hin := (sites (l+k)).mpr ⟨k, ⟨hlen, by simp [h]⟩, rfl⟩
      rw [hy _ hin, at_k, h]
      rfl

theorem cylinder_split {S : Finset ℤ} {i : ℤ} (hi : i ∉ S) (x : ℤ → Bool) :
    cylinder S x = cylinder (insert i S) (Function.update x i false) ∪
      cylinder (insert i S) (Function.update x i true) := by
  have e (b : Bool) (y : ℤ → Bool) :
      y ∈ cylinder (insert i S) (Function.update x i b) ↔
      y i = b ∧ y ∈ cylinder S x := by
    constructor
    · intro h
      refine ⟨by simpa using h i (Finset.mem_insert_self i S), ?_⟩
      intro j hj
      have ne : j ≠ i := fun hji => hi (hji ▸ hj)
      simpa [ne] using h j (Finset.mem_insert_of_mem hj)
    · rintro ⟨hb, hy⟩ j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa using hb
      · have ne : j ≠ i := fun hji => hi (hji ▸ hj)
        simpa [ne] using hy j hj
  ext y
  rw [Set.mem_union, e, e]
  cases y i <;> simp

theorem cylinder_disjoint (S : Finset ℤ) (i : ℤ) (x : ℤ → Bool) :
    Disjoint (cylinder (insert i S) (Function.update x i false))
      (cylinder (insert i S) (Function.update x i true)) := by
  refine Set.disjoint_left.mpr fun y h₀ h₁ => ?_
  have e₀ := h₀ i (Finset.mem_insert_self i S)
  have e₁ := h₁ i (Finset.mem_insert_self i S)
  simp at e₀ e₁
  simp [e₀] at e₁


/-! ## Finite restrictions -/

/-- Extend a finite configuration arbitrarily outside its index set. -/
def fill (J : Finset ℤ) (y : J → Bool) (i : ℤ) : Bool :=
  if hi : i ∈ J then y ⟨i, hi⟩ else false

theorem fill_at {J : Finset ℤ} (y : J → Bool) (i : ℤ) (hi : i ∈ J) :
    fill J y i = y ⟨i, hi⟩ := by simp [fill, hi]

theorem restrict_fill (J : Finset ℤ) (y : J → Bool) :
    J.restrict (π := fun _ => Bool) (fill J y) = y :=
  funext fun i => fill_at y i i.2

theorem cylinder_restrict (J : Finset ℤ) (x : ℤ → Bool) :
    cylinder J x = J.restrict (π := fun _ => Bool) ⁻¹' {J.restrict x} := by
  ext y
  change (∀ i ∈ J, y i = x i) ↔ J.restrict (π := fun _ => Bool) y = J.restrict x
  exact ⟨fun h => funext fun i => h i i.2, fun h i hi => congrFun h ⟨i, hi⟩⟩

theorem fill_preimage {S J : Finset ℤ} (sub : S ⊆ J) (x : ℤ → Bool) :
    fill J ⁻¹' cylinder S x = Finset.restrict₂ (π := fun _ => Bool) sub ⁻¹' {S.restrict x} := by
  rw [cylinder_restrict, ← Set.preimage_comp]
  have e : S.restrict (π := fun _ => Bool) ∘ fill J = Finset.restrict₂ (π := fun _ => Bool) sub := by
    funext y i
    exact fill_at y i (sub i.2)
  rw [e]

theorem fill_preimage_self (J : Finset ℤ) (x : ℤ → Bool) :
    fill J ⁻¹' cylinder J x = {J.restrict (π := fun _ => Bool) x} := by
  rw [fill_preimage (Finset.Subset.refl J)]
  rfl

/-! ## Finite assignments

Only the sites in `S` are fixed. The endpoints used in `weight` are arbitrary,
as expressed by `weight_eq`. -/

variable {W : List (Option Bool) → ℝ} (h : WindowLaw W)

private def lower (S : Finset ℤ) : ℤ := (insert 0 S).min' (by simp)
private def upper (S : Finset ℤ) : ℤ := (insert 0 S).max' (by simp)

private theorem bounds {S : Finset ℤ} {i : ℤ} (hi : i ∈ S) :
    lower S ≤ i ∧ i ≤ upper S :=
  ⟨Finset.min'_le _ i (Finset.mem_insert_of_mem hi),
   Finset.le_max' _ i (Finset.mem_insert_of_mem hi)⟩

/-- Weight assigned to the cylinder fixing `x` on a given finite set. -/
noncomputable def weight (W : List (Option Bool) → ℝ) (S : Finset ℤ) (x : ℤ → Bool) : ℝ :=
  W (readWindow (label S x) (lower S) (upper S - lower S + 1).toNat)

include h

theorem weight_nonneg (S : Finset ℤ) (x : ℤ → Bool) : 0 ≤ weight W S x :=
  h.nonneg _

theorem weight_eq (S : Finset ℤ) (x : ℤ → Bool) (l : ℤ) (n : ℕ)
    (c : ∀ i ∈ S, l ≤ i ∧ i < l + n) :
    weight W S x = W (readWindow (label S x) l n) := by
  apply readWindow_eq h.left h.right
  · intro i hi
    have := bounds (S := S) (i := i) (by simpa [label] using hi)
    omega
  · intro i hi
    exact c i (by simpa [label] using hi)

theorem weight_empty (x : ℤ → Bool) : weight W ∅ x = 1 := by
  rw [h.weight_eq _ _ 0 0 (by simp), readWindow, h.empty]

omit h in
theorem weight_congr {S : Finset ℤ} {x y : ℤ → Bool} (e : ∀ i ∈ S, x i = y i) :
    weight W S x = weight W S y := by
  have he : label S x = label S y := by
    funext i
    by_cases hi : i ∈ S
    · simp [label, hi, e i hi]
    · simp [label, hi]
  rw [weight, weight, he]

/-- Completing one more site partitions the original weight. -/
theorem weight_split {S : Finset ℤ} {i : ℤ} (hi : i ∉ S) (x : ℤ → Bool) :
    weight W S x = weight W (insert i S) (Function.update x i false) +
      weight W (insert i S) (Function.update x i true) := by
  let l := lower (insert i S)
  let m := (i-l).toNat
  let n := (upper (insert i S) - i).toNat
  have bi := bounds (Finset.mem_insert_self i S)
  have cut : l + (m : ℤ) = i := by unfold m l; omega
  have c : ∀ j ∈ insert i S, l ≤ j ∧ j < l + ↑(m + (n+1)) := by
    intro j hj
    have bj := bounds hj
    unfold m n l
    omega
  have e (b : Bool) : weight W (insert i S) (Function.update x i b) =
      W (readWindow (label S x) l m ++ some b :: readWindow (label S x) (i+1) n) := by
    rw [h.weight_eq _ _ _ _ c]
    have eq : ∀ j, j ≠ i →
        label (insert i S) (Function.update x i b) j = label S x j := by
      intro j hj
      simp [label, hj]
    rw [readWindow_change eq m n cut]
    simp [label]
  rw [e, e, ← h.split, h.weight_eq S x l (m + (n+1))
    (fun j hj => c j (Finset.mem_insert_of_mem hj)),
    readWindow_change (f := label S x) (g := label S x) (fun _ _ => rfl) m n cut]
  simp [label, hi]

/-- A cut with two intervening free sites. Either side may be empty. -/
theorem weight_cut (A B : Finset ℤ) (x : ℤ → Bool) (k : ℤ)
    (ha : ∀ i ∈ A, i < k) (hb : ∀ i ∈ B, k+2 ≤ i) :
    weight W (A ∪ B) x = weight W A x * weight W B x := by
  let l := lower (insert k A)
  let m := (k-l).toNat
  let n := (upper B - (k+2) + 1).toNat
  have cut : l + (m : ℤ) = k := by
    have := bounds (Finset.mem_insert_self k A)
    unfold m l
    omega
  have ca : ∀ i ∈ A, l ≤ i ∧ i < l + m := by
    intro i hi
    exact ⟨(bounds (Finset.mem_insert_of_mem (b := k) hi)).1, cut.symm ▸ ha i hi⟩
  have cb : ∀ i ∈ B, k+2 ≤ i ∧ i < k+2 + n := by
    intro i hi
    have := bounds hi
    exact ⟨hb i hi, by unfold n; omega⟩
  have cu : ∀ i ∈ A ∪ B, l ≤ i ∧ i < l + ↑(m + (n+2)) := by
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
  have eb : readWindow (label (A ∪ B) x) (k+2) n = readWindow (label B x) (k+2) n := by
    apply readWindow_congr
    intro i hi _
    have : i ∉ A := fun hiA => by have := ha i hiA; omega
    simp [label, this]
  have free (i : ℤ) (h₁ : k ≤ i) (h₂ : i < k+2) : label (A ∪ B) x i = none := by
    have na : i ∉ A := fun hi => by have := ha i hi; omega
    have nb : i ∉ B := fun hi => by have := hb i hi; omega
    simp [label, na, nb]
  rw [h.weight_eq _ _ _ _ cu, h.weight_eq _ _ _ _ ca, h.weight_eq _ _ _ _ cb,
    readWindow_add, cut, readWindow.eq_2 _ k, readWindow.eq_2 _ (k+1),
    free k (by omega) (by omega), free (k+1) (by omega) (by omega),
    show k+1+1 = k+2 by omega, ea, eb, h.gap]

/-- The selected sites need not occur in two ordered blocks. Peel off all
sites strictly before the first change of colour. -/
theorem weight_union (A B : Finset ℤ) (x : ℤ → Bool)
    (far : ∀ a ∈ A, ∀ b ∈ B, 3 ≤ |a - b|) :
    weight W (A ∪ B) x = weight W A x * weight W B x := by
  suffices aux : ∀ r : ℕ, ∀ S T : Finset ℤ, S.card + T.card ≤ r →
      (∀ s ∈ S, ∀ t ∈ T, 3 ≤ |s - t|) →
      weight W (S ∪ T) x = weight W S x * weight W T x from
    aux _ A B le_rfl far
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    have peel (S T : Finset ℤ) (size : S.card + T.card ≤ r)
        (sep : ∀ s ∈ S, ∀ t ∈ T, 3 ≤ |s-t|)
        (s t : ℤ) (hs : s ∈ S) (ht : t ∈ T) (lt : s < t)
        (first : ∀ i ∈ T, t ≤ i) :
        weight W (S ∪ T) x = weight W S x * weight W T x := by
      let L := S.filter (· < t-2)
      let R := S.filter (t ≤ ·)
      have eq : S = L ∪ R := by
        ext i
        simp only [L, R, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hi
          have d := le_abs.mp (sep i hi t ht)
          by_cases hlt : i < t-2
          · exact .inl ⟨hi, hlt⟩
          · exact .inr ⟨hi, by omega⟩
        · exact fun h => h.elim And.left And.left
      have hl : ∀ i ∈ L, i < t-2 := fun _ hi => (Finset.mem_filter.mp hi).2
      have hr : ∀ i ∈ R, t-2+2 ≤ i := by
        intro i hi
        have := (Finset.mem_filter.mp hi).2
        omega
      have hu : ∀ i ∈ R ∪ T, t-2+2 ≤ i := by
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
      have recut := ih (R.card + T.card) (by omega) R T le_rfl
        (fun i hi => sep i (sub hi))
      rw [eq, Finset.union_assoc, h.weight_cut _ _ _ _ hl hu,
        h.weight_cut _ _ _ _ hl hr, recut, mul_assoc]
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
    · rw [Finset.union_comm, mul_comm]
      apply peel T S (by omega) _ _ _ ht hs gt (fun i hi => S.min'_le i hi)
      intro i hi j hj
      rw [abs_sub_comm]
      exact sep j hj i hi

/-! ## The projective family

Use one atom per assignment, then sum out forgotten bits by descending
induction on the prescribed subset. In particular normalization follows
by forgetting all bits. -/

open MeasureTheory

/-- Finite measure specified by the exact weights on `J`. -/
noncomputable def finiteLaw (W : List (Option Bool) → ℝ) (J : Finset ℤ) :
    Measure (J → Bool) :=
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
    have next := ih (r-1) (by omega) (insert i T) hsub
      (by rw [Finset.card_insert_of_notMem hi]; omega)
    rw [cylinder_split hi, Set.preimage_union, measure_union
      ((cylinder_disjoint T i y).preimage (fill J)) (Set.to_countable _).measurableSet,
      next, next, h.weight_split hi, ENNReal.ofReal_add (h.weight_nonneg _ _) (h.weight_nonneg _ _)]

theorem finiteLaw_probability (J : Finset ℤ) : IsProbabilityMeasure (finiteLaw W J) := by
  constructor
  have e := h.finiteLaw_apply (Finset.empty_subset J) (fun _ => false)
  simpa [cylinder, h.weight_empty] using e

/-- Restricting the law to any smaller index set gives its finite law. -/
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

omit h in
theorem measurableSet_maskEvent (l : ℤ) (w : List (Option Bool)) :
    MeasurableSet (maskEvent l w) := by
  obtain ⟨S, x, _, _, e⟩ := mask_cylinder l w
  rw [e, cylinder_restrict]
  exact (Finset.measurable_restrict (X := fun _ : ℤ => Bool) S) (measurableSet_singleton _)

/-! ## The coordinate process

Following the all-one event argument in `Renewal.Extension`, use the
uniqueness and independence criteria of `Renewal.Moments`. Here the
input is the full system of mask weights, with no formula in terms
of pair probabilities. -/

open Renewal

theorem weight_translate (k : ℤ) (S : Finset ℤ) (x : ℤ → Bool) :
    weight W (translate k S) x = weight W S (fun i => x (i+k)) := by
  let l := lower S
  let n := (upper S - l + 1).toNat
  have c : ∀ i ∈ S, l ≤ i ∧ i < l + n := by
    intro i hi
    have := bounds hi
    unfold n l
    omega
  have ck : ∀ i ∈ translate k S, l+k ≤ i ∧ i < l+k + n := by
    intro i hi
    have := c _ (mem_translate.mp hi)
    omega
  rw [h.weight_eq _ _ _ _ ck, h.weight_eq _ _ _ _ c]
  apply congrArg W
  exact readWindow_translate k (by intro j; simp [label]) l n

/-- All-one probabilities suffice for stationarity, exclusion and
independence on arbitrary (possibly infinite) separated selections. -/
theorem hardCore_of_ones {μ : Measure (ℤ → Bool)} [IsProbabilityMeasure μ]
    (m : ∀ S : Finset ℤ, μ (ones S) = ENNReal.ofReal (weight W S (fun _ => true))) :
    HardCore (fun i x => x i) μ where
  probability := inferInstance
  measurable i := measurable_pi_apply i
  stationary k := by
    have mk : Measurable fun (x : ℤ → Bool) i => x (i+k) :=
      Measurable.of_eval fun i => measurable_pi_apply (i+k)
    have m₀ : Measurable fun (x : ℤ → Bool) i => x i := measurable_id
    have := (Measure.isProbabilityMeasure_map_iff (μ := μ) mk.aemeasurable).mpr inferInstance
    refine ext_ones fun S => ?_
    have e : (fun (x : ℤ → Bool) i => x (i+k)) ⁻¹' ones S = ones (translate k S) := by
      ext x
      simp only [Set.mem_preimage, mem_ones, mem_translate]
      exact ⟨fun H i hi => by simpa using H (i-k) hi, fun H i hi => H (i+k) (by simpa using hi)⟩
    rw [Measure.map_apply mk (measurableSet_ones S), Measure.map_apply m₀ (measurableSet_ones S),
      e, m, h.weight_translate]
    exact (m S).symm
  exclusion i := by
    have c : ∀ j ∈ ({i, i+1} : Finset ℤ), i ≤ j ∧ j < i + ↑(2 : ℕ) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      omega
    have e : μ (ones {i, i+1}) = 0 := by
      rw [m, h.weight_eq _ _ _ _ c]
      simp [readWindow, label, h.exclusion]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp e] with x hx H
    exact hx (by simpa [ones] using H)
  independent S T d := by
    refine indepFun_ones (Measurable.of_eval fun i => measurable_pi_apply i.1)
      (Measurable.of_eval fun i => measurable_pi_apply i.1) fun A B => ?_
    let A' := A.map (Function.Embedding.subtype (· ∈ S))
    let B' := B.map (Function.Embedding.subtype (· ∈ T))
    have ea : (fun (x : ℤ → Bool) (s : S) => x s) ⁻¹' ones A = ones A' := by
      ext x; simp [ones, A']
    have eb : (fun (x : ℤ → Bool) (t : T) => x t) ⁻¹' ones B = ones B' := by
      ext x; simp [ones, B']
    have far : ∀ s ∈ A', ∀ t ∈ B', 3 ≤ |s-t| := by
      intro s hs t ht
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hs
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp ht
      exact d _ u.2 _ v.2
    rw [ea, eb, ones_inter, m, m, m, h.weight_union _ _ _ far,
      ENNReal.ofReal_mul (h.weight_nonneg _ _)]

/-- The window lemma. One law realizes every mask at every integer offset. -/
theorem exists_realization :
    ∃ μ : Measure (ℤ → Bool), Renewal.HardCore (fun i x => x i) μ ∧
      Renewal.density (fun i x => x i) μ = W [some true] ∧
      ∀ l w, μ.real (maskEvent l w) = W w := by
  obtain ⟨μ, hμ, m⟩ := h.exists_measure
  have mones (S : Finset ℤ) : μ (ones S) = ENNReal.ofReal (weight W S (fun _ => true)) :=
    m S (fun _ => true)
  refine ⟨μ, h.hardCore_of_ones mones, ?_, ?_⟩
  · have e : {x : ℤ → Bool | x 0 = true} = ones {0} := by ext x; simp [ones]
    change μ.real {x | x 0 = true} = _
    rw [Measure.real, e, mones, ENNReal.toReal_ofReal (h.weight_nonneg _ _),
      h.weight_eq _ _ 0 1 (by simp)]
    simp [readWindow, label]
  · intro l w
    obtain ⟨S, x, c, hw, he⟩ := mask_cylinder l w
    rw [Measure.real, he, m, ENNReal.toReal_ofReal (h.weight_nonneg _ _),
      h.weight_eq _ _ _ _ c, hw]

/-- A stationary two-dependent hard-core process at the singleton weight. -/
theorem exists_hardCore :
    ∃ μ : Measure (ℤ → Bool), Renewal.HardCore (fun i x => x i) μ ∧
      Renewal.density (fun i x => x i) μ = W [some true] := by
  obtain ⟨μ, hc, d, _⟩ := h.exists_realization
  exact ⟨μ, hc, d⟩

end WindowLaw
end HardCoreTransfer

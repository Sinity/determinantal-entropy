import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Exact finite excess log loss for fresh adaptive probes. Sites start at zero.
A word is the set of its one positions. The cylinder p S x fixes the bits
of x on S. See exactFinite for the minimax statement and finiteLaw for
the translation from a finite joint distribution. -/

open Finset
noncomputable section
namespace Exact
abbrev Bits := Finset ℕ
abbrev Table := Bits → Bits → ℝ
structure Law (p : Table) : Prop where
  empty : ∀ x, p ∅ x = 1
  nn : ∀ S x, 0 ≤ p S x
  localize : ∀ S x y, (∀ i ∈ S, i ∈ x ↔ i ∈ y) → p S x = p S y
  split : ∀ S x i, i ∉ S →
    p (insert i S) (insert i x) + p (insert i S) (x.erase i) = p S x
  cut : ∀ A B x k, (∀ i ∈ A, i < k) → (∀ i ∈ B, k < i) →
    p (A ∪ B) x = p A x * p B x

variable {p : Table}
lemma Law.anti (h : Law p) (x : Bits) {A B : Bits} (hab : A ⊆ B) :
    p B x ≤ p A x := by
  suffices ∀ C : Bits, p (C ∪ A) x ≤ p A x by
    simpa [union_eq_left.mpr hab] using this B
  intro C
  induction C using Finset.induction_on with
  | empty => simp
  | @insert i C _ ih =>
    rw [insert_union]
    apply le_trans _ ih
    by_cases hi : i ∈ C ∪ A
    · rw [insert_eq_of_mem hi]
    rw [← h.split (C ∪ A) x i hi]
    by_cases hx : i ∈ x
    · rw [insert_eq_of_mem hx]
      exact le_add_of_nonneg_right (h.nn _ _)
    · rw [erase_eq_of_notMem hx]
      exact le_add_of_nonneg_left (h.nn _ _)

def info (p : Table) (A x : Bits) := -Real.log (p A x) / Real.log 2
lemma mono (h : Law p) {A B x : Bits} (hab : A ⊆ B) (hx : 0 < p B x) :
    info p A x ≤ info p B x :=
  div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hx (h.anti x hab)))
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

/-- Probes can repeat. The leaf records the distinct addresses on its path. -/
inductive Tree where
  | stop
  | ask (i : ℕ) (yes no : Tree)

def Tree.seen : Tree → Bits → Bits
  | .stop, _ => ∅
  | .ask i a b, x => insert i (if i ∈ x then a.seen x else b.seen x)

def Legal (i w : ℕ) : Tree → Prop
  | .stop => True
  | .ask j a b => j < i ∧ ∃ v, w = v+1 ∧ Legal i v a ∧ Legal i v b

lemma bound {i w : ℕ} {t : Tree} (ht : Legal i w t) (x : Bits) :
    t.seen x ⊆ range i ∧ (t.seen x).card ≤ w := by
  induction t generalizing w with
  | stop => simp [Tree.seen]
  | ask j a b ha hb =>
    obtain ⟨hj,v,rfl,ha',hb'⟩ := ht
    have aux (S : Bits) (hs : S ⊆ range i ∧ S.card ≤ v) :
        insert j S ⊆ range i ∧ (insert j S).card ≤ v+1 :=
      ⟨insert_subset (mem_range.mpr hj) hs.1, (card_insert_le _ _).trans (Nat.succ_le_succ hs.2)⟩
    rw [Tree.seen]
    split
    · exact aux _ (ha ha')
    · exact aux _ (hb hb')

lemma fixed {i w : ℕ} {S : Bits} (hs : S ⊆ range i) (hw : S.card ≤ w) :
    ∃ t, Legal i w t ∧ ∀ x, t.seen x = S := by
  induction S using Finset.induction_on generalizing w with
  | empty => exact ⟨.stop, trivial, fun _ => rfl⟩
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj] at hw
    obtain ⟨a,b⟩ := insert_subset_iff.mp hs
    obtain ⟨t,ht,he⟩ := ih (w := w-1) b (by omega)
    exact ⟨.ask j t t, ⟨mem_range.mp a,w-1,by omega,ht,ht⟩, by simp [Tree.seen,he]⟩

/-- Cumulative Bayes surprisal. Each site starts from a fresh tree. -/
inductive Plan (p : Table) (w : ℕ) : ℕ → (Bits → ℝ) → Prop where
  | nil : Plan p w 0 (fun _ => 0)
  | fair {i f} : Plan p w i f → Plan p w (i+1) (fun x => f x + 1)
  | next {i f t} : Plan p w i f → Legal i w t →
    Plan p w (i+1) (fun x => f x + (info p (insert i (t.seen x)) x - info p (t.seen x) x))

def Good (p : Table) (w n q : ℕ) (A : Bits) :=
  A ⊆ range n ∧ ∃ f, Plan p w n f ∧ ∀ x, 0 < p (range n) x →
    f x ≤ (q : ℝ) + info p A x

lemma extend {a r w q : ℕ} {A : Bits} (h : Law p) (g : Good p w a q A)
    (gap : ∀ i ∈ A, i+1 < a) (hr : r ≤ w+1) :
    Good p w (a+r) q (A ∪ Ico a (a+r)) := by
  induction r with
  | zero => simpa using g
  | succ r ih =>
    obtain ⟨hs,f,hf,hu⟩ := ih (by omega)
    let i := a+r
    let B := Ico a i
    have hb : B ⊆ range i := fun j hj => mem_range.mpr (mem_Ico.mp hj).2
    obtain ⟨t,ht,he⟩ := fixed (w := w) hb (by simp [B,i]; omega)
    have eq : Ico a (a+r.succ) = insert i B := by
      ext j
      simp only [mem_Ico,mem_insert,B,i]
      omega
    rw [eq]
    refine ⟨?_,_,Plan.next hf ht,?_⟩
    · rw [union_insert, Nat.add_succ, range_add_one]
      exact insert_subset_insert i hs
    intro x hx
    rw [Nat.add_succ, range_add_one] at hx
    have pos {C : Bits} (hc : C ⊆ insert i (range i)) := hx.trans_le (h.anti x hc)
    have add (C : Bits) (hc : C ⊆ insert i (range i)) (hl : ∀ j ∈ C, a ≤ j) :
        info p (A ∪ C) x = info p A x + info p C x := by
      by_cases ha : a = 0
      · have : A = ∅ := by simpa [ha] using g.1
        simp [this,info,h.empty]
      have hp := pos ((subset_union_left (s₂ := B) : A ⊆ A ∪ B).trans
        (hs.trans (subset_insert i _)))
      unfold info
      rw [h.cut A C x (a-1) (fun j hj => by have := gap j hj; omega)
        (fun j hj => by have := hl j hj; omega), Real.log_mul hp.ne' (pos hc).ne']
      ring
    simp only [he]
    have h₁ := add B (hb.trans (subset_insert _ _)) (fun j hj => (mem_Ico.mp hj).1)
    have h₂ := add (insert i B) (insert_subset_insert i hb) (by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact Nat.le_add_right _ _
      · exact (mem_Ico.mp hj).1)
    change f x + (info p (insert i B) x - info p B x) ≤ ↑q + info p (A ∪ insert i B) x
    have prev : f x ≤ ↑q + info p (A ∪ B) x := hu x (pos (subset_insert _ _))
    linarith

lemma chunks (h : Law p) (w q : ℕ) :
    ∃ A, Good p w ((w+2)*q) q A ∧ ∀ j ∈ A, j+1 < (w+2)*q := by
  induction q with
  | zero =>
    refine ⟨∅,⟨by simp, _,Plan.nil,?_⟩,by simp⟩
    simp [info,h.empty]
  | succ q ih =>
    obtain ⟨A,g,gap⟩ := ih
    obtain ⟨hs,f,hf,hu⟩ := extend h g gap (le_refl (w+1))
    rw [Nat.mul_succ, ← Nat.add_assoc _ (w+1) 1]
    refine ⟨_,⟨hs.trans (range_mono (Nat.le_succ _)),_,Plan.fair hf,?_⟩,?_⟩
    · intro x hx
      have := hu x (hx.trans_le (h.anti x (range_mono (Nat.le_succ _))))
      push_cast
      linarith
    · intro j hj
      exact Nat.succ_lt_succ (mem_range.mp (hs hj))

theorem upper (h : Law p) (w n : ℕ) :
    ∃ f, Plan p w n f ∧ ∀ x, 0 < p (range n) x →
      f x ≤ ↑(n/(w+2)) + info p (range n) x := by
  obtain ⟨A,g,gap⟩ := chunks h w (n/(w+2))
  have hr := Nat.mod_lt n (by omega : 0 < w+2)
  have e := extend (r := n%(w+2)) h g gap (by omega)
  rw [Nat.div_add_mod] at e
  obtain ⟨hs,f,hf,hu⟩ := e
  exact ⟨f,hf,fun x hx => (hu x hx).trans (add_le_add_right (mono h hs hx) _)⟩

/-- Each complete even block doubles the density. A partial block has factor one. -/
def factor (D S x : Bits) : ℝ :=
  if D ⊆ S then if (D ∩ x).card % 2 = 0 then 2 else 0 else 1

def block (d q : ℕ) := Ico (d*q) (d*(q+1))
def parity (d : ℕ) : ℕ → Table
  | 0 => fun S _ => (1/2 : ℝ)^S.card
  | q+1 => fun S x => parity d q S x * factor (block d q) S x

lemma same (D S x y : Bits) (he : ∀ i ∈ S, i ∈ x ↔ i ∈ y) :
    factor D S x = factor D S y := by
  unfold factor
  split
  next hd =>
    have : D ∩ x = D ∩ y := by
      ext i
      by_cases hi : i ∈ D
      · simp [hi,he i (hd hi)]
      · simp [hi]
    rw [this]
  · rfl

lemma outside {D S x y : Bits} {i : ℕ} (hi : i ∉ D)
    (he : ∀ j, j ≠ i → (j ∈ y ↔ j ∈ x)) :
    factor D (insert i S) y = factor D S x := by
  have sub : D ⊆ insert i S ↔ D ⊆ S := by
    refine ⟨fun hs j hj => ?_,fun h => h.trans (subset_insert _ _)⟩
    exact (mem_insert.mp (hs hj)).resolve_left (by rintro rfl; contradiction)
  have eq : D ∩ y = D ∩ x := by
    ext j
    by_cases hj : j ∈ D
    · simp [hj,he j (by rintro rfl; contradiction)]
    · simp [hj]
  simp [factor,sub,eq]

lemma fresh (d q : ℕ) (S x : Bits) (i : ℕ) (hi : d*q ≤ i) (hs : i ∉ S)
    (y : Bits) (he : ∀ j, j ≠ i → (j ∈ y ↔ j ∈ x)) :
    parity d q (insert i S) y = parity d q S x / 2 := by
  induction q with
  | zero => simp only [parity,card_insert_of_notMem hs,pow_succ]; ring
  | succ q ih =>
    have hn : i ∉ block d q := fun h => (mem_Ico.mp h).2.not_ge hi
    simp only [parity]
    rw [outside hn he,ih (by rw [Nat.mul_succ] at hi; omega)]
    ring

lemma toggle {D S : Bits} {i : ℕ} (hi : i ∈ D) (x : Bits) :
    factor D (insert i S) (insert i x) + factor D (insert i S) (x.erase i) = 2 := by
  have eq : D ∩ insert i x = insert i (D ∩ x.erase i) := by
    ext j
    by_cases hj : j = i
    · simp [hj,hi]
    · simp [hj]
  unfold factor
  rw [eq,card_insert_of_notMem (by simp)]
  split
  · split <;> split <;> first | norm_num; done | omega
  · norm_num

lemma separated (d q : ℕ) (hd : 0 < d) (A B x : Bits) (k : ℕ)
    (ha : ∀ j ∈ A, j < k) (hb : ∀ j ∈ B, k < j) :
    factor (block d q) (A ∪ B) x = factor (block d q) A x * factor (block d q) B x := by
  have lo : d*q ∈ block d q := mem_Ico.mpr ⟨le_rfl,by rw [Nat.mul_succ]; omega⟩
  have cross (h : block d q ⊆ A ∪ B) : block d q ⊆ A ∨ block d q ⊆ B := by
    by_cases hk : k < d*q
    · right
      intro j hj
      exact (mem_union.mp (h hj)).resolve_left (fun hj' =>
        (ha j hj').not_ge (hk.le.trans (mem_Ico.mp hj).1))
    have hend : d*(q+1) ≤ k := by
      by_contra! hlt
      rcases mem_union.mp (h (mem_Ico.mpr ⟨le_of_not_gt hk,hlt⟩)) with a|b
      · exact lt_irrefl _ (ha _ a)
      · exact lt_irrefl _ (hb _ b)
    left
    intro j hj
    exact (mem_union.mp (h hj)).resolve_right (fun b =>
      (hb j b).not_ge ((mem_Ico.mp hj).2.le.trans hend))
  by_cases a : block d q ⊆ A
  · have b : ¬block d q ⊆ B := fun b => (ha _ (a lo)).not_ge (hb _ (b lo)).le
    simp [factor,a,b,a.trans (subset_union_left (s₂ := B))]
  by_cases b : block d q ⊆ B
  · simp [factor,a,b,b.trans (subset_union_right (s₁ := A))]
  have c : ¬block d q ⊆ A ∪ B := fun h => (cross h).elim a b
  simp [factor,a,b,c]

lemma size (d q : ℕ) : (block d q).card = d := by
  simp [block,Nat.mul_succ]

theorem witness (d : ℕ) (hd : 0 < d) (q : ℕ) : Law (parity d q) := by
  induction q with
  | zero =>
    constructor
    · simp [parity]
    · intro S x; simp only [parity]; positivity
    · simp [parity]
    · intro S x i hi
      simp only [parity,card_insert_of_notMem hi,pow_succ]
      ring
    · intro A B x k ha hb
      have dis : Disjoint A B := disjoint_left.mpr fun i a b => (ha i a).not_ge (hb i b).le
      simp only [parity,card_union_of_disjoint dis,pow_add]
  | succ q ih =>
    constructor
    · intro x
      have hn : ¬block d q ⊆ ∅ := by
        intro hs
        have := card_le_card hs
        rw [size,card_empty] at this
        omega
      simp [parity,ih.empty,factor,hn]
    · intro S x
      simp only [parity]
      apply mul_nonneg (ih.nn _ _)
      unfold factor
      split_ifs <;> norm_num
    · intro S x y he
      simp only [parity,ih.localize S x y he,same _ S x y he]
    · intro S x i hs
      have yes : ∀ j, j ≠ i → (j ∈ insert i x ↔ j ∈ x) := by
        intro j hj; simp [hj]
      have no : ∀ j, j ≠ i → (j ∈ x.erase i ↔ j ∈ x) := by
        intro j hj; simp [hj]
      simp only [parity]
      by_cases hi : i ∈ block d q
      · have hn : ¬block d q ⊆ S := fun h => hs (h hi)
        have eq : factor (block d q) S x = 1 := ite_eq_right hn
        rw [fresh d q S x i (mem_Ico.mp hi).1 hs _ yes,
          fresh d q S x i (mem_Ico.mp hi).1 hs _ no,← mul_add,toggle hi,eq]
        ring
      · rw [outside hi yes,outside hi no,← add_mul,ih.split S x i hs]
    · intro A B x k ha hb
      simp only [parity,ih.cut A B x k ha hb,separated d q hd A B x k ha hb]
      ring

lemma small {S : Bits} {d : ℕ} (hs : S.card < d) (q : ℕ) (x : Bits) :
    parity d q S x = (1/2 : ℝ)^S.card := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have hn : ¬block d q ⊆ S := by
      intro h
      have := card_le_card h
      rw [size] at this
      omega
    simp [parity,ih,factor,hn]

lemma logHalf (m : ℕ) :
    -Real.log ((1/2 : ℝ)^m) / Real.log 2 = ↑m := by
  rw [Real.log_pow,Real.log_div one_ne_zero (by norm_num),Real.log_one]
  have h := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  field_simp
  ring

lemma oneBit {i w : ℕ} {t : Tree} (ht : Legal i w t) (q : ℕ) (x : Bits) :
    info (parity (w+2) q) (insert i (t.seen x)) x -
      info (parity (w+2) q) (t.seen x) x = 1 := by
  obtain ⟨hb,hc⟩ := bound ht x
  have hn : i ∉ t.seen x := fun hi => (lt_irrefl i) (mem_range.mp (hb hi))
  have hlt : (insert i (t.seen x)).card < w+2 := by rw [card_insert_of_notMem hn]; omega
  simp only [info,small hlt,small (show (t.seen x).card < w+2 by omega),logHalf,
    card_insert_of_notMem hn]
  push_cast
  ring

lemma forced {w n q : ℕ} {f : Bits → ℝ} (hf : Plan (parity (w+2) q) w n f)
    (x : Bits) : f x = ↑n := by
  induction hf with
  | nil => simp
  | fair _ ih => simp [ih]
  | @next i f t _ ht ih => simp only [ih,oneBit ht,Nat.cast_succ]

lemma full {n d q : ℕ} (hn : d*q ≤ n) (x : Bits) (hx : 0 < parity d q (range n) x) :
    parity d q (range n) x = (1/2 : ℝ)^n * 2^q := by
  induction q with
  | zero => simp [parity]
  | succ q ih =>
    have hs : block d q ⊆ range n := fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le hn)
    simp only [parity,factor,ite_eq_left hs] at hx ⊢
    split at hx
    next he =>
      rw [ite_eq_left he,ih (by rw [Nat.mul_succ] at hn; omega) (by linarith),pow_succ (2:ℝ)]
      ring
    next => simp at hx

theorem lower (w n : ℕ) :
    ∃ p, Law p ∧ ∀ f, Plan p w n f → ∀ x, 0 < p (range n) x →
      f x = ↑(n/(w+2)) + info p (range n) x := by
  refine ⟨parity (w+2) (n/(w+2)),witness _ (by omega) _,?_⟩
  intro f hf x hx
  rw [forced hf,info,full (Nat.mul_div_le n (w+2)) x hx,
    Real.log_mul (by positivity) (by positivity),Real.log_pow (2:ℝ)]
  have he := logHalf n
  have hp := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  field_simp at he ⊢
  linarith

def mean (p : Table) (A : Bits) (f : Bits → ℝ) :=
  ∑ x ∈ A.powerset, p A x * f x

def LocalOn (A : Bits) (f : Bits → ℝ) :=
  ∀ x y : Bits, (∀ j ∈ A, j ∈ x ↔ j ∈ y) → f x = f y

lemma marginal (h : Law p) {A B : Bits} (hab : A ⊆ B) {f : Bits → ℝ} (hf : LocalOn A f) :
    mean p B f = mean p A f := by
  suffices ∀ C : Bits, mean p (C ∪ A) f = mean p A f by
    simpa [union_eq_left.mpr hab] using this B
  intro C
  induction C using Finset.induction_on with
  | empty => simp
  | @insert j C _ ih =>
    rw [insert_union,← ih]
    by_cases hj : j ∈ C ∪ A
    · rw [insert_eq_of_mem hj]
    unfold mean
    rw [sum_powerset_insert hj,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    have hn : j ∉ x := fun a => hj (mem_powerset.mp hx a)
    have e := h.split (C ∪ A) x j hj
    rw [erase_eq_of_notMem hn, add_comm] at e
    have he : f (insert j x) = f x := by
      apply hf
      intro i hi
      have ne : i ≠ j := by rintro rfl; exact hj (mem_union_right _ hi)
      simp [ne]
    rw [he,← add_mul,e]

lemma mass (h : Law p) (A : Bits) (r : ℝ) : mean p A (fun _ => r) = r := by
  rw [marginal h (empty_subset A) (fun _ _ _ => rfl)]
  simp [mean,h.empty]

lemma compare (h : Law p) (A : Bits) {f g : Bits → ℝ}
    (hle : ∀ x, 0 < p A x → f x ≤ g x) : mean p A f ≤ mean p A g := by
  apply sum_le_sum
  intro x _
  rcases (h.nn A x).eq_or_lt with he|hp
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (hle x hp) hp.le

lemma addMean (p : Table) (A : Bits) (f g : Bits → ℝ) :
    mean p A (fun x => f x + g x) = mean p A f + mean p A g := by
  simp [mean,mul_add,sum_add_distrib]

/-- Same answers on the realized path force the same path. -/
lemma path (t : Tree) (x y : Bits) (he : ∀ j ∈ t.seen x, j ∈ x ↔ j ∈ y) :
    t.seen x = t.seen y := by
  induction t with
  | stop => rfl
  | ask j a b ha hb =>
    have e := he j (by simp [Tree.seen])
    by_cases hj : j ∈ x
    · simp only [Tree.seen,ite_eq_left hj,ite_eq_left (e.mp hj)] at he ⊢
      rw [ha (fun k hk => he k (mem_insert_of_mem hk))]
    · simp only [Tree.seen,ite_eq_right hj,ite_eq_right (mt e.mpr hj)] at he ⊢
      rw [hb (fun k hk => he k (mem_insert_of_mem hk))]

lemma logPair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a+b ≤ 1) :
    2 ≤ -Real.log a / Real.log 2 + -Real.log b / Real.log 2 := by
  have hp : a*b ≤ (1/2 : ℝ)^2 := by nlinarith [sq_nonneg (a-b)]
  have he := Real.log_le_log (mul_pos ha hb) hp
  rw [Real.log_mul ha.ne' hb.ne',Real.log_pow,Real.log_div one_ne_zero (by norm_num),
    Real.log_one] at he
  rw [← add_div, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  push_cast at he
  linarith

/-- Any finite log losses satisfying the necessary leaf inequality.
Leaves are allowed different costs on zero and one. -/
inductive Score (i : ℕ) : Tree → (Bits → ℝ) → Prop where
  | leaf (a b : ℝ) : 2 ≤ a+b → Score i .stop (fun x => if i ∈ x then b else a)
  | branch {j a b f g} : Score i a f → Score i b g →
      Score i (.ask j a b) (fun x => if j ∈ x then f x else g x)

lemma forecast (i : ℕ) {u : ℝ} (hu : 0 < u) (hv : u < 1) :
    Score i .stop (fun x => if i ∈ x then -Real.log u / Real.log 2
      else -Real.log (1-u) / Real.log 2) :=
  .leaf _ _ (logPair (sub_pos.mpr hv) hu (by linarith))

lemma leafMean {w q i : ℕ} {S N : Bits} (hi : i ∉ S) (hs : S.card ≤ w)
    (sub : insert i S ⊆ N) {m : Bits → ℝ} (hm : LocalOn S m) (hn : ∀ x, 0 ≤ m x)
    (a b : ℝ) (hab : 2 ≤ a+b) :
    mean (parity (w+2) q) N m ≤
    mean (parity (w+2) q) N (fun x => m x * (if i ∈ x then b else a)) := by
  have h := witness (w+2) (by omega) q
  have hloc : LocalOn (insert i S) (fun x => m x * (if i ∈ x then b else a)) := by
    intro x y he
    simp only [hm x y (fun j hj => he j (mem_insert_of_mem hj)),he i (mem_insert_self _ _)]
  rw [marginal h ((subset_insert _ _).trans sub) hm,marginal h sub hloc]
  unfold mean
  rw [sum_powerset_insert hi,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have hn' : i ∉ x := fun a => hi (mem_powerset.mp hx a)
  have he : m (insert i x) = m x := by
    apply hm
    intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    simp [ne]
  have lt : (insert i S).card < w+2 := by rw [card_insert_of_notMem hi]; omega
  simp only [small lt,small (show S.card < w+2 by omega),card_insert_of_notMem hi,
    pow_succ,he,ite_eq_right hn',ite_eq_left (mem_insert_self _ _)]
  have hp := mul_le_mul_of_nonneg_left hab
    (mul_nonneg (by positivity : 0 ≤ (1/2:ℝ)^S.card) (hn x))
  linarith

lemma treeMean {w q i v : ℕ} {t : Tree} {g : Bits → ℝ} (sc : Score i t g)
    (ht : Legal i v t) {S N : Bits} (hi : i ∈ N) (hr : range i ⊆ N)
    (hs : S ⊆ range i) (hw : S.card + v ≤ w)
    {m : Bits → ℝ} (hm : LocalOn S m) (hn : ∀ x, 0 ≤ m x) :
    mean (parity (w+2) q) N m ≤ mean (parity (w+2) q) N (fun x => m x * g x) := by
  induction sc generalizing S v m with
  | leaf a b hab =>
    exact leafMean (fun h => (lt_irrefl i) (mem_range.mp (hs h))) (by omega)
      (insert_subset hi (hs.trans hr)) hm hn a b hab
  | @branch j a b f g _ _ ha hb =>
    obtain ⟨hj,v,rfl,hta,htb⟩ := ht
    have sub := insert_subset (mem_range.mpr hj) hs
    have hw' : (insert j S).card + v ≤ w := by have := card_insert_le j S; omega
    let l : Bits → ℝ := fun x => if j ∈ x then m x else 0
    let r : Bits → ℝ := fun x => if j ∈ x then 0 else m x
    have hl : LocalOn (insert j S) l := by
      intro x y he
      simp only [l,he j (mem_insert_self _ _),hm x y (fun k hk => he k (mem_insert_of_mem hk))]
    have hrr : LocalOn (insert j S) r := by
      intro x y he
      simp only [r,he j (mem_insert_self _ _),hm x y (fun k hk => he k (mem_insert_of_mem hk))]
    have e := add_le_add (ha hta sub hw' hl (by intro x; unfold l; split <;> simp [hn]))
      (hb htb sub hw' hrr (by intro x; unfold r; split <;> simp [hn]))
    rw [← addMean,← addMean] at e
    have left : (fun x => l x + r x) = m := by funext x; by_cases h : j ∈ x <;> simp [l,r,h]
    have right : (fun x => l x * f x + r x * g x) =
        (fun x => m x * (if j ∈ x then f x else g x)) := by
      funext x; by_cases h : j ∈ x <;> simp [l,r,h]
    rw [left,right] at e
    exact e

def entropy (p : Table) (A : Bits) := mean p A (info p A)

lemma entropyMarginal (h : Law p) {A B : Bits} (hab : A ⊆ B) :
    mean p B (info p A) = entropy p A :=
  marginal h hab (fun x y he => by simp [info,h.localize A x y he])

theorem runEntropy (h : Law p) (A B : Bits) (k : ℕ)
    (ha : ∀ i ∈ A, i < k) (hb : ∀ i ∈ B, k < i) :
    entropy p (A ∪ B) = entropy p A + entropy p B := by
  rw [← entropyMarginal h (show A ⊆ A ∪ B from subset_union_left),
      ← entropyMarginal h (show B ⊆ A ∪ B from subset_union_right),← addMean]
  unfold entropy mean
  apply sum_congr rfl
  intro x _
  rcases (h.nn (A ∪ B) x).eq_or_lt with he|hp
  · rw [← he]; simp
  have pa := hp.trans_le (h.anti x subset_union_left)
  have pb := hp.trans_le (h.anti x subset_union_right)
  unfold info
  rw [h.cut A B x k ha hb,Real.log_mul pa.ne' pb.ne']
  ring

/-- Ratio forecasts at a reachable path form a binary law. -/
theorem normalized (h : Law p) {i w : ℕ} {t : Tree} (ht : Legal i w t)
    (x : Bits) (hx : 0 < p (range (i+1)) x) :
    let S := t.seen x
    0 < p S x ∧
    p (insert i S) (insert i x) / p S x + p (insert i S) (x.erase i) / p S x = 1 ∧
    info p (insert i S) x - info p S x =
      -Real.log (p (insert i S) x / p S x) / Real.log 2 := by
  have hs := (bound ht x).1
  have hi : i ∉ t.seen x := fun a => lt_irrefl _ (mem_range.mp (hs a))
  rw [range_add_one] at hx
  have hp := hx.trans_le (h.anti x (insert_subset_insert i hs))
  have hd := hp.trans_le (h.anti x (subset_insert i _))
  refine ⟨hd,?_,?_⟩
  · rw [← add_div,h.split _ _ _ hi,div_self hd.ne']
  · unfold info
    rw [Real.log_div hp.ne' hd.ne']
    ring

inductive Strategy (p : Table) (w : ℕ) : ℕ → (Bits → ℝ) → Prop where
  | start : Strategy p w 0 (fun _ => 0)
  | step {i f t g} : Strategy p w i f → Legal i w t → Score i t g →
      Strategy p w (i+1) (fun x => f x + g x)

  | bayes {i f t} : Strategy p w i f → Legal i w t →
      Strategy p w (i+1) (fun x => f x + (info p (insert i (t.seen x)) x - info p (t.seen x) x))

lemma Plan.toStrategy {w n : ℕ} {f : Bits → ℝ} (hf : Plan p w n f) :
    Strategy p w n f := by
  induction hf with
  | nil => exact .start
  | @fair i _ _ ih =>
    exact .step ih (t := .stop) trivial (by
      simpa using (Score.leaf (i := i) 1 1 (by norm_num)))
  | next _ ht ih => exact .bayes ih ht

lemma strategyMean {w q i n : ℕ} {f : Bits → ℝ} (hf : Strategy (parity (w+2) q) w i f) (hi : i ≤ n) :
    (i : ℝ) ≤ mean (parity (w+2) q) (range n) f := by
  have h := witness (w+2) (by omega) q
  induction hf with
  | start => simp [mass h]
  | @bayes i f t _ ht ih =>
    simp only [oneBit ht,addMean,mass h,Nat.cast_succ]
    exact add_le_add (ih (by omega)) le_rfl
  | @step i f t g _ ht sc ih =>
    have e := treeMean (w := w) (q := q) (S := ∅) (m := fun _ => 1) sc ht
      (mem_range.mpr (show i < n by omega)) (range_mono (by omega)) (empty_subset _)
      (by simp) (fun _ _ _ => rfl) (fun _ => zero_le_one)
    rw [mass h] at e
    simp only [one_mul] at e
    rw [addMean,Nat.cast_succ]
    exact add_le_add (ih (by omega)) e

theorem upperExpected (h : Law p) (w n : ℕ) :
    ∃ f, Plan p w n f ∧ mean p (range n) f - entropy p (range n) ≤ ↑(n/(w+2)) := by
  obtain ⟨f,hf,hu⟩ := upper h w n
  refine ⟨f,hf,sub_le_iff_le_add.mpr ?_⟩
  have e := compare h (range n) (f := f)
    (g := fun x => ↑(n/(w+2)) + info p (range n) x) hu
  rw [addMean,mass h] at e
  exact e

theorem lowerExpected (w n : ℕ) :
    let p := parity (w+2) (n/(w+2))
    Law p ∧ entropy p (range n) = ↑n - (↑(n/(w+2)) : ℝ) ∧
    ∀ f, Strategy p w n f → ↑(n/(w+2)) ≤ mean p (range n) f - entropy p (range n) := by
  let P := parity (w+2) (n/(w+2))
  have h : Law P := witness _ (by omega) _
  have ent : entropy P (range n) = ↑n - (↑(n/(w+2)) : ℝ) := by
    rw [← mass h (range n) ((n:ℝ) - ↑(n/(w+2)))]
    unfold entropy mean
    apply sum_congr rfl
    intro x _
    rcases (h.nn (range n) x).eq_or_lt with he|hp
    · simp [← he]
    congr 1
    unfold info P
    rw [full (Nat.mul_div_le n (w+2)) x hp,Real.log_mul (by positivity) (by positivity),
      Real.log_pow (2:ℝ)]
    have el := logHalf n
    have hn := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    field_simp at el ⊢
    linarith
  refine ⟨h,ent,?_⟩
  intro f hf
  change _ ≤ mean P (range n) f - entropy P (range n)
  rw [ent]
  have e : (n:ℝ) ≤ mean P (range n) f := strategyMean hf le_rfl
  linarith

/-- Worst guaranteed excess over full joint entropy, in bits. -/
def values (w n : ℕ) : Set ℝ :=
  {r | ∃ p, Law p ∧ ∀ f, Strategy p w n f →
      r ≤ mean p (range n) f - entropy p (range n)}

theorem exactFinite (w n : ℕ) :
    IsGreatest (values w n) (↑(n/(w+2)) : ℝ) := by
  obtain ⟨h,_,hl⟩ := lowerExpected w n
  refine ⟨⟨_,h,hl⟩,?_⟩
  rintro r ⟨p,hp,hr⟩
  obtain ⟨f,hf,hu⟩ := upperExpected hp w n
  exact (hr f hf.toStrategy).trans hu

theorem boundary : IsGreatest (values 0 2) 1 ∧ IsGreatest (values 3 4) 0 ∧
    IsGreatest (values 0 0) 0 := by
  exact ⟨by simpa using exactFinite 0 2,by simpa using exactFinite 3 4,
    by simpa using exactFinite 0 0⟩

/-- Starting from an ordinary finite probability vector. Outside N the bits are zero. -/
def cyl (N : Bits) (μ : Bits → ℝ) : Table := fun S x =>
  ∑ y ∈ N.powerset, if y ∩ S = x ∩ S then μ y else 0

lemma atom (N : Bits) (μ : Bits → ℝ) {x : Bits} (hx : x ⊆ N) :
    cyl N μ N x = μ x := by
  unfold cyl
  rw [sum_eq_single_of_mem x (mem_powerset.mpr hx)]
  · simp
  intro y hy hn
  rw [inter_eq_left.mpr (mem_powerset.mp hy),inter_eq_left.mpr hx,ite_eq_right hn]

theorem finiteLaw (N : Bits) (μ : Bits → ℝ)
    (nn : ∀ y ∈ N.powerset, 0 ≤ μ y) (total : ∑ y ∈ N.powerset, μ y = 1)
    (sep : ∀ A B : Bits, A ⊆ N → B ⊆ N → ∀ x k, (∀ i ∈ A, i < k) →
      (∀ i ∈ B, k < i) → cyl N μ (A ∪ B) x = cyl N μ A x * cyl N μ B x) :
    Law (cyl N μ) := by
  constructor
  · simp [cyl,total]
  · intro S x
    apply sum_nonneg
    intro y hy
    split
    · exact nn y hy
    · exact le_rfl
  · intro S x y he
    have e : x ∩ S = y ∩ S := by
      ext i
      by_cases hi : i ∈ S
      · simp [hi,he i hi]
      · simp [hi]
    simp [cyl,e]
  · intro S x i hi
    unfold cyl
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    have yes : y ∩ insert i S = insert i x ∩ insert i S ↔ i ∈ y ∧ y ∩ S = x ∩ S := by
      constructor
      · intro h
        have a : i ∈ y ∩ insert i S := by rw [h]; simp
        refine ⟨(mem_inter.mp a).1,?_⟩
        ext j
        by_cases hj : j = i
        · simp [hj,hi]
        · simpa [hj] using (show j ∈ y ∩ insert i S ↔ j ∈ insert i x ∩ insert i S by rw [h])
      rintro ⟨ha,h⟩
      ext j
      by_cases hj : j = i
      · simp [hj,ha]
      · simpa [hj] using (show j ∈ y ∩ S ↔ j ∈ x ∩ S by rw [h])
    have no : y ∩ insert i S = x.erase i ∩ insert i S ↔ i ∉ y ∧ y ∩ S = x ∩ S := by
      constructor
      · intro h
        have a : i ∉ y ∩ insert i S := by rw [h]; simp
        refine ⟨by simpa using a,?_⟩
        ext j
        by_cases hj : j = i
        · simp [hj,hi]
        · simpa [hj] using (show j ∈ y ∩ insert i S ↔ j ∈ x.erase i ∩ insert i S by rw [h])
      rintro ⟨ha,h⟩
      ext j
      by_cases hj : j = i
      · simp [hj,ha]
      · simpa [hj] using (show j ∈ y ∩ S ↔ j ∈ x ∩ S by rw [h])
    simp only [yes,no]
    by_cases h : i ∈ y <;> simp [h]
  · intro A B x k ha hb
    have miss (S : Bits) (bad : ¬ x ∩ S ⊆ N) : cyl N μ S x = 0 := by
      apply sum_eq_zero
      intro y hy
      have hn : y ∩ S ≠ x ∩ S := by
        intro e
        apply bad
        rw [← e]
        exact inter_subset_left.trans (mem_powerset.mp hy)
      simp [hn]
    have clip (S : Bits) (ok : x ∩ S ⊆ N) : cyl N μ S x = cyl N μ (S ∩ N) x := by
      apply sum_congr rfl
      intro y hy
      rw [← inter_assoc,← inter_assoc,inter_eq_left.mpr ok,
        inter_eq_left.mpr (show y ∩ S ⊆ N from inter_subset_left.trans (mem_powerset.mp hy))]
    by_cases a : x ∩ A ⊆ N
    · by_cases b : x ∩ B ⊆ N
      · have both : x ∩ (A ∪ B) ⊆ N := by rw [inter_union_distrib_left]; exact union_subset a b
        rw [clip _ both,clip A a,clip B b,union_inter_distrib_right]
        exact sep _ _ inter_subset_right inter_subset_right x k
          (fun i hi => ha i (mem_inter.mp hi).1) (fun i hi => hb i (mem_inter.mp hi).1)
      · rw [miss B b, mul_zero]
        exact miss _ (fun h => b ((inter_subset_inter (Subset.refl _) subset_union_right).trans h))
    · rw [miss A a,zero_mul]
      exact miss _ (fun h => a ((inter_subset_inter (Subset.refl _) subset_union_left).trans h))

theorem history (h : Law p) (n : ℕ) : Plan p n n (info p (range n)) := by
  suffices ∀ i ≤ n, Plan p n i (info p (range i)) from this n le_rfl
  intro i hi
  induction i with
  | zero =>
    have e : info p (range 0) = fun _ => 0 := by funext x; simp [info,h.empty]
    rw [e]
    exact .nil
  | succ i ih =>
    obtain ⟨t,ht,he⟩ := fixed (S := range i) (i := i) (w := n) (Subset.refl _) (by simp; omega)
    have plan := Plan.next (ih (by omega)) ht
    simpa [he,range_add_one] using plan

/-- Every prescribed small pattern extends to a positive atom. -/
theorem supported {N S : Bits} (hs : S ⊆ N) {d : ℕ} (hd : S.card < d) (q : ℕ)
    (x : Bits) : ∃ y ∈ N.powerset, 0 < parity d q N y ∧ y ∩ S = x ∩ S := by
  let f : Bits → ℝ := fun y => if y ∩ S = x ∩ S then 1 else 0
  have h := witness d (by omega) q
  have hl : LocalOn S f := by
    intro y z he
    have e : y ∩ S = z ∩ S := by
      ext i
      by_cases hi : i ∈ S
      · simp [hi,he i hi]
      · simp [hi]
    simp [f,e]
  have pos : 0 < mean (parity d q) N f := by
    rw [marginal h hs hl]
    refine sum_pos' (fun y _ => mul_nonneg (h.nn _ _) ?_) ⟨x ∩ S,
      mem_powerset.mpr inter_subset_right,?_⟩
    · unfold f; split <;> norm_num
    · simp [f,small hd]
  by_contra! contra
  apply pos.not_ge
  apply sum_nonpos
  intro y hy
  rcases (h.nn N y).eq_or_lt with he|hp
  · simp [← he]
  · simp [f,contra y hy hp]

theorem bothOutcomes {n i w : ℕ} (hi : i < n) {t : Tree} (ht : Legal i w t)
    (x : Bits) (b : Bool) :
    ∃ y ∈ (range n).powerset, 0 < parity (w+2) (n/(w+2)) (range n) y ∧
      (∀ j ∈ t.seen x, j ∈ y ↔ j ∈ x) ∧ (i ∈ y ↔ b = true) := by
  obtain ⟨hs,hc⟩ := bound ht x
  let z := if b then insert i x else x.erase i
  obtain ⟨y,hy,hp,he⟩ := supported (d := w+2)
    (insert_subset (mem_range.mpr hi) (hs.trans (range_mono hi.le)))
    (by have := card_insert_le i (t.seen x); omega) (n/(w+2)) z
  have agree (j : ℕ) (hj : j ∈ insert i (t.seen x)) : j ∈ y ↔ j ∈ z := by
    simpa [hj] using (show j ∈ y ∩ insert i (t.seen x) ↔ j ∈ z ∩ insert i (t.seen x) by rw [he])
  refine ⟨y,hy,hp,?_,?_⟩
  · intro j hj
    have ne := (mem_range.mp (hs hj)).ne
    rw [agree j (mem_insert_of_mem hj)]
    cases b <;> simp [z,ne]
  · rw [agree i (mem_insert_self _ _)]
    cases b <;> simp [z]

theorem finiteCoins (w n : ℕ) {α : Type} (seeds : Finset α) (wt : α → ℝ)
    (hn : ∀ a ∈ seeds, 0 ≤ wt a) (ht : ∑ a ∈ seeds, wt a = 1)
    (f : α → Bits → ℝ)
    (hf : ∀ a ∈ seeds, Strategy (parity (w+2) (n/(w+2))) w n (f a)) :
    let p := parity (w+2) (n/(w+2))
    (↑(n/(w+2)) : ℝ) ≤ ∑ a ∈ seeds, wt a * (mean p (range n) (f a) - entropy p (range n)) := by
  have low := (lowerExpected w n).2.2
  have e := sum_le_sum (s := seeds) (fun a ha =>
    mul_le_mul_of_nonneg_left (low _ (hf a ha)) (hn a ha))
  rw [← sum_mul,ht,one_mul] at e
  exact e

#print axioms bothOutcomes
#print axioms finiteCoins
#check exactFinite
#check upper
#check lowerExpected
#check runEntropy
#check finiteLaw
#print axioms exactFinite
#print axioms lower
#print axioms runEntropy
#print axioms path
#print axioms normalized
#print axioms forecast
#print axioms boundary
#print axioms finiteLaw
#print axioms atom
#print axioms history
end Exact

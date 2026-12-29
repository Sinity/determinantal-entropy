import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Int.Notation
import Mathlib.Data.Set.Basic

/-! Mask and word events before taking probabilities. All site indices start at zero. -/

namespace Renewal

/-- Required sites of the mask starting at i. A false bit advances without imposing a test. -/
def maskSites (i : ℤ) : List Bool → Finset ℤ
  | [] => ∅
  | false :: v => maskSites (i + 1) v
  | true :: v => insert i (maskSites (i + 1) v)

theorem mem_maskSites {n i : ℤ} {v : List Bool} :
    n ∈ maskSites i v ↔ ∃ j : ℕ, v[j]? = some true ∧ n = i + j := by
  induction v generalizing i with
  | nil => simp [maskSites]
  | cons b v ih =>
    have step : n ∈ maskSites i (b :: v) ↔
        (b = true ∧ n = i) ∨ n ∈ maskSites (i + 1) v := by
      cases b <;> simp [maskSites]
    rw [step, ih]
    constructor
    · rintro (⟨hb, hn⟩ | ⟨j, hj, hn⟩)
      · exact ⟨0, by simp [hb], by omega⟩
      · exact ⟨j + 1, hj, by omega⟩
    · rintro ⟨_ | j, hj, hn⟩
      · exact .inl ⟨by simpa using hj, by omega⟩
      · exact .inr ⟨j, hj, by omega⟩

theorem maskSites_bounds {n i : ℤ} {v : List Bool} (hn : n ∈ maskSites i v) :
    i ≤ n ∧ n < i + v.length := by
  obtain ⟨j, hj, rfl⟩ := mem_maskSites.mp hn
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hj
  omega

theorem maskSites_append (i : ℤ) (u v : List Bool) :
    maskSites i (u ++ v) = maskSites i u ∪ maskSites (i + u.length) v := by
  induction u generalizing i with
  | nil => simp [maskSites]
  | cons b u ih =>
    have e : i + ((b :: u).length : ℤ) = i + 1 + u.length := by
      rw [List.length_cons]; omega
    cases b <;> simp only [List.cons_append, maskSites, ih, e, Finset.insert_union]

theorem maskSites_snoc (v : List Bool) (b : Bool) :
    maskSites 0 (v ++ [b]) =
      if b then insert (v.length : ℤ) (maskSites 0 v) else maskSites 0 v := by
  cases b <;> simp [maskSites_append, maskSites]

variable {Ω : Type*} (X : ℤ → Ω → Bool)

/-- Every bit of the suffix has to match, including zero bits. -/
def wordEvent (i : ℤ) : List Bool → Set Ω
  | [] => Set.univ
  | b :: w => {ω | X i ω = b} ∩ wordEvent (i + 1) w

/-- A mask followed immediately by an exact word. -/
def mixedEvent (v w : List Bool) : Set Ω :=
  {ω | ∀ i ∈ maskSites 0 v, X i ω = true} ∩ wordEvent X v.length w

theorem mem_wordEvent {i : ℤ} {w : List Bool} {ω : Ω} :
    ω ∈ wordEvent X i w ↔ ∀ (k : ℕ) (b : Bool), w[k]? = some b → X (i + k) ω = b := by
  induction w generalizing i with
  | nil => simp [wordEvent]
  | cons b w ih =>
    rw [wordEvent, Set.mem_inter_iff, ih]
    constructor
    · rintro ⟨h, ht⟩ (_ | k) a ha
      · have : b = a := by simpa using ha
        subst a
        simpa using (show X i ω = b from h)
      · rw [show i + ((k + 1 : ℕ) : ℤ) = i + 1 + k by omega]
        exact ht k a ha
    · intro h
      constructor
      · change X i ω = b
        simpa using h 0 b rfl
      · intro k a ha
        rw [show i + 1 + k = i + ((k + 1 : ℕ) : ℤ) by omega]
        exact h (k + 1) a ha

/-- Index specification independent of both recursive constructions. -/
theorem mem_mixedEvent {v w : List Bool} {ω : Ω} :
    ω ∈ mixedEvent X v w ↔
      (∀ j : ℕ, v[j]? = some true → X j ω = true) ∧
      ∀ (k : ℕ) (b : Bool), w[k]? = some b → X ((v.length : ℤ) + k) ω = b := by
  rw [mixedEvent, Set.mem_inter_iff, mem_wordEvent]
  apply and_congr_left'
  constructor
  · intro h j hj
    exact h _ (mem_maskSites.mpr ⟨j, hj, by omega⟩)
  · intro h n hn
    obtain ⟨j, hj, rfl⟩ := mem_maskSites.mp hn
    simpa using h j hj

theorem mixedEvent_one (v w : List Bool) :
    mixedEvent X v (true :: w) = mixedEvent X (v ++ [true]) w := by
  ext ω
  simp [mixedEvent, maskSites_snoc, wordEvent, and_assoc, and_left_comm, and_comm]

theorem mixedEvent_disjoint (v w : List Bool) :
    Disjoint (mixedEvent X v (false :: w)) (mixedEvent X v (true :: w)) := by
  apply Set.disjoint_left.mpr
  intro ω h₀ h₁
  have e : false = true := h₀.2.1.symm.trans h₁.2.1
  cases e

theorem mixedEvent_split (v w : List Bool) :
    mixedEvent X v (false :: w) ∪ mixedEvent X v (true :: w) =
      mixedEvent X (v ++ [false]) w := by
  ext ω
  cases e : X v.length ω <;> simp [mixedEvent, maskSites_snoc, wordEvent, e]

#print axioms mem_mixedEvent
#print axioms mixedEvent_split

end Renewal

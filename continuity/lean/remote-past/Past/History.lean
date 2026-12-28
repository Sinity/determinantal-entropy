-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Past.Extreme
import RemotePast

/-! Histories as lists, newest bit first. The forecasts of the process satisfy every hypothesis of
    `RemotePast.Side`, and its averages over words are integrals over the process. -/
noncomputable section
namespace Past
open MeasureTheory Filter Topology Finset

/-- The configuration that reads the history s before the origin and ones beyond it. -/
def conf : List Bool → ℤ → Bool
  | [], _ => true
  | b :: s, i => if i = -1 then b else conf s (i + 1)

/-- The n most recent bits, newest first. -/
def hist : ℕ → (ℤ → Bool) → List Bool
  | 0, _ => []
  | n + 1, ω => ω (-1) :: hist n (shift (-1) ω)

lemma hist_length (n : ℕ) (ω : ℤ → Bool) : (hist n ω).length = n := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih => simp [hist, ih]

lemma conf_hist (n : ℕ) (ω : ℤ → Bool) {i : ℤ} (hi : i < 0) : conf (hist n ω) i = tail n ω i := by
  induction n generalizing ω i with
  | zero => simp [hist, conf, tail, hi]
  | succ n ih =>
    rw [hist, conf]
    split_ifs with q
    · subst q; simp [tail]
    · rw [ih _ (by omega)]
      simp only [tail, shift]
      push_cast
      split_ifs <;> first | rfl | omega | (congr 1; omega)

lemma conf_ones (n : ℕ) (i : ℤ) : conf (List.replicate n true) i = true := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, conf, ih]; simp

lemma conf_far (s : List Bool) {i : ℤ} (hi : i < -(s.length : ℤ)) : conf s i = true := by
  induction s generalizing i with
  | nil => rfl
  | cons b s ih =>
    rw [List.length_cons] at hi
    push_cast at hi
    rw [conf, ite_eq_right (by omega), ih (by omega)]

/-- The event that the history is s and the k bits before it are ones. -/
def block (k : ℕ) (s : List Bool) : Set (ℤ → Bool) := cyl (recent (s.length + k)) (conf s)

/-- The prediction after the history s and k earlier ones. -/
def cast (μ : Measure (ℤ → Bool)) (k : ℕ) (s : List Bool) : ℝ :=
  given μ (recent (s.length + k)) (conf s) {0}

lemma cast_hist (μ : Measure (ℤ → Bool)) (n k : ℕ) (ω : ℤ → Bool) :
    cast μ k (hist n ω) = low μ n k ω := by
  rw [cast, hist_length]
  exact given_congr (fun i hi => conf_hist n ω (recent_neg i hi)) _

lemma block_meas (k : ℕ) (s : List Bool) : MeasurableSet (block k s) := meas_cyl _ _

lemma block_cons (k : ℕ) (b : Bool) (s : List Bool) :
    block k (b :: s) = shift (-1) ⁻¹' (block k s ∩ {ω | ω 0 = b}) := by
  ext ω
  simp only [block, cyl, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, shift, mem_recent,
    List.length_cons, conf]
  push_cast
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h (i + -1) (by omega)
      rwa [ite_eq_right (by omega), show i + -1 + 1 = i by ring] at this
    · have := h (-1) (by omega)
      simpa using this
  · rintro ⟨h, h0⟩ i hi
    split_ifs with q
    · subst q; simpa using h0
    · have := h (i + 1) (by omega)
      rwa [show i + 1 + -1 = i by ring] at this

lemma hist_block {n : ℕ} {s : List Bool} (hs : s.length = n) (ω : ℤ → Bool) :
    hist n ω = s ↔ ω ∈ block 0 s := by
  induction s generalizing n ω with
  | nil => subst hs; simp [hist, block, recent, cyl]
  | cons b s ih =>
    subst hs
    rw [block_cons, Set.mem_preimage, Set.mem_inter_iff, ← ih rfl, List.length_cons, hist,
      List.cons.injEq, and_comm]
    simp [shift]

section process
variable {s : Symbol} {μ : Measure (ℤ → Bool)} (h : Strict μ s.kernel)
include h

lemma block_pos (k : ℕ) (l : List Bool) : 0 < μ.real (block k l) := h.word_pos _ _

lemma block_true (k : ℕ) (l : List Bool) :
    μ.real (block k (true :: l)) = cast μ k l * μ.real (block k l) := by
  rw [block_cons, s.real_shift h.dpp _ ((block_meas k l).inter (meas_site 0 true)), cast,
    given_single]
  exact (div_mul_cancel₀ _ (block_pos h k l).ne').symm

lemma block_false (k : ℕ) (l : List Bool) :
    μ.real (block k (false :: l)) = (1 - cast μ k l) * μ.real (block k l) := by
  have := h.dpp.prob
  have a := block_true h k l
  rw [block_cons, s.real_shift h.dpp _ ((block_meas k l).inter (meas_site 0 _))] at a ⊢
  have b := measureReal_inter_add_sdiff (μ := μ) (s := block k l) (meas_site 0 true)
  have e : block k l ∩ {ω | ω 0 = false} = block k l \ {ω | ω 0 = true} := by ext; simp
  rw [e]; linarith

lemma cast_valid (k : ℕ) : RemotePast.Valid (cast μ k) := by
  intro l
  constructor
  · have a := block_true h k l
    have b := block_pos h k l
    have c := block_pos h k (true :: l)
    rw [a] at c
    exact (pos_iff_pos_of_mul_pos c).mpr b
  · have a := block_false h k l
    have b := block_pos h k l
    have c := block_pos h k (false :: l)
    rw [a] at c
    exact sub_pos.mp ((pos_iff_pos_of_mul_pos c).mpr b)

/-- Chain rule: products of forecasts are word probabilities. -/
lemma mass_block (k : ℕ) (l w : List Bool) :
    RemotePast.mass (cast μ k) l w * μ.real (block k l) = μ.real (block k (w.reverse ++ l)) := by
  induction w generalizing l with
  | nil => simp [RemotePast.mass]
  | cons b w ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, ← ih]
    cases b
    · rw [RemotePast.mass, block_false h]; ring
    · rw [RemotePast.mass, block_true h]; ring

lemma mass_word (w : List Bool) :
    RemotePast.mass (cast μ 0) [] w = μ.real (block 0 w.reverse) := by
  have := h.dpp.prob
  have a := mass_block h 0 [] w
  have b : block 0 [] = Set.univ := by ext; simp [block, recent, cyl]
  rwa [b, probReal_univ, mul_one, List.append_nil] at a

/-- Regression for the event on the exterior. -/
lemma block_regression (k : ℕ) (l : List Bool) :
    μ.real (block 0 l) * μ.real (block k (List.replicate l.length true)) ≤
      μ.real (block 0 (List.replicate l.length true)) * μ.real (block k l) := by
  set n := l.length with hn
  have split (l : List Bool) : block k l = block 0 l ∩ ones (far l.length k) := by
    rw [block, recent_add, cyl_union, block, add_zero]
    congr 1
    exact cyl_congr fun i hi => conf_far l (mem_Ico.mp hi).2
  have r := h.flip (far_disj n k) (conf l) (T := recent n) le_rfl
  rw [given, given, fill_ones] at r
  have o : ones (recent n) = block 0 (List.replicate n true) := by
    rw [block, List.length_replicate, add_zero]
    exact cyl_congr fun i _ => (conf_ones n i).symm
  have o' : cyl (recent n) (conf l) = block 0 l := by rw [block, ← hn, add_zero]
  rw [o, o'] at r
  have e1 := split l
  have e2 := split (List.replicate n true)
  rw [List.length_replicate] at e2
  rw [← hn] at e1
  rw [← e1, ← e2, div_le_div_iff₀ (block_pos h _ _) (block_pos h _ _)] at r
  linarith

/-- The forecasts of a process with GM f > 0 satisfy every hypothesis of `RemotePast.Side`. -/
def side (ha : 0 < GM s.f) : RemotePast.Side where
  P := cast μ 0
  Q := cast μ
  L l := ⨅ k, cast μ k l
  a := GM s.f
  pos := ha
  ordinary := cast_valid h 0
  forced := cast_valid h
  decreases k l := by
    have := low_anti h l.length (conf l) (Nat.zero_le k)
    have e (k : ℕ) : low μ l.length k (conf l) = cast μ k l := by
      refine given_congr (fun i _ => ?_) _
      by_cases q : i < -(l.length : ℤ)
      · simp [tail, q, conf_far l q]
      · simp [tail, q]
    simpa only [e] using this
  floor k j := by
    have : cast μ k (List.replicate j true) = given μ (recent (j + k)) (fun _ => true) {0} := by
      rw [cast, List.length_replicate]
      exact given_congr (fun i _ => conf_ones j i) _
    rw [this]
    exact mean_le_given h recent_neg
  regression k w := by
    have p := block_pos h k []
    refine le_of_mul_le_mul_right ?_ p
    have r := block_regression h k w.reverse
    rw [List.length_reverse] at r
    rw [mul_assoc, mul_assoc, mass_block h, mass_block h, mass_word h, mass_word h,
      List.append_nil, List.append_nil, List.reverse_replicate]
    exact r
  exhaustion l := by
    have e (k : ℕ) : low μ l.length k (conf l) = cast μ k l := by
      refine given_congr (fun i _ => ?_) _
      by_cases q : i < -(l.length : ℤ)
      · simp [tail, q, conf_far l q]
      · simp [tail, q]
    have a := tendsto_atTop_ciInf (low_anti h l.length (conf l)) (low_bdd l.length (conf l))
    simpa only [e] using a

end process
end Past

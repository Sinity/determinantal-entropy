-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Past.History

/-! Averages over words are integrals. The width bound of `RemotePast` and its limit, for the process. -/
noncomputable section
namespace Past
open MeasureTheory Filter Topology Finset

/-- A function of finitely many bits is measurable. -/
lemma meas_local {X : Type*} [MeasurableSpace X] (F : Finset ℤ) {Φ : (ℤ → Bool) → X}
    (h : ∀ x y : ℤ → Bool, (∀ i ∈ F, x i = y i) → Φ x = Φ y) : Measurable Φ := by
  let ext (x : F → Bool) : ℤ → Bool := fun i => if hi : i ∈ F then x ⟨i, hi⟩ else true
  have e : Φ = (Φ ∘ ext) ∘ fun ω : ℤ → Bool => fun i : F => ω i := by
    funext ω
    exact h _ _ fun i hi => by simp [ext, hi]
  rw [e]
  exact (measurable_of_finite _).comp (Measurable.of_eval fun i => measurable_pi_apply i.1)

lemma finite_local {X : Type*} (F : Finset ℤ) {Φ : (ℤ → Bool) → X}
    (h : ∀ x y : ℤ → Bool, (∀ i ∈ F, x i = y i) → Φ x = Φ y) : (Set.range Φ).Finite := by
  let ext (x : F → Bool) : ℤ → Bool := fun i => if hi : i ∈ F then x ⟨i, hi⟩ else true
  refine (Set.finite_range (Φ ∘ ext)).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨fun i => ω i, h _ _ fun i hi => by simp [ext, hi]⟩

/-- A real function of finitely many bits is integrable. -/
lemma int_local {μ : Measure (ℤ → Bool)} [IsFiniteMeasure μ] (F : Finset ℤ) {Φ : (ℤ → Bool) → ℝ}
    (h : ∀ x y : ℤ → Bool, (∀ i ∈ F, x i = y i) → Φ x = Φ y) : Integrable Φ μ := by
  obtain ⟨C, hC⟩ := ((finite_local F h).image norm).bddAbove
  exact Integrable.of_bound (meas_local F h).aestronglyMeasurable C
    (.of_forall fun ω => hC ⟨_, ⟨ω, rfl⟩, rfl⟩)

lemma shift_zero (ω : ℤ → Bool) : shift 0 ω = ω := by funext i; simp [shift]

lemma pred_meas (μ : Measure (ℤ → Bool)) (n : ℕ) : Measurable (pred μ n) :=
  meas_local (recent n) fun _ _ e => pred_congr e

lemma hist_congr {n : ℕ} {x y : ℤ → Bool} (h : ∀ i ∈ recent n, x i = y i) :
    hist n x = hist n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [hist, hist, h (-1) (by simp [mem_recent])]
    congr 1
    refine ih fun i hi => h (i + -1) ?_
    simp only [mem_recent] at hi ⊢
    push_cast; omega

section process
variable {s : Symbol} {μ : Measure (ℤ → Bool)} (h : Strict μ s.kernel)
include h

lemma lower_meas (n : ℕ) : Measurable (lower μ (recent n)) :=
  meas_local (recent n) fun _ _ e => lower_congr h e

lemma upper_congr {n : ℕ} {x y : ℤ → Bool} (e : ∀ i ∈ recent n, x i = y i) :
    upper μ (recent n) x = upper μ (recent n) y := by
  rw [upper_swap h, upper_swap h]
  unfold lower forced
  have (E : Finset ℤ) : seen (recent n) E true (swap x) = seen (recent n) E true (swap y) := by
    ext η
    refine and_congr_left fun _ => forall₂_congr fun i hi => ?_
    simp [swap, e i hi]
  simp only [this]

lemma upper_meas (n : ℕ) : Measurable (upper μ (recent n)) :=
  meas_local (recent n) fun _ _ e => upper_congr h e

/-- The recursive average `RemotePast.mean` is an integral over the process. -/
theorem mean_int (g : List Bool → ℝ) (l : List Bool) (j : ℕ) :
    ∫ ω in shift (-(j:ℤ)) ⁻¹' block 0 l, g (hist (l.length + j) ω) ∂μ =
      μ.real (block 0 l) * RemotePast.mean (cast μ 0) g l j := by
  have := h.dpp.prob
  induction j generalizing l with
  | zero =>
    have e : shift (-((0:ℕ):ℤ)) ⁻¹' block 0 l = block 0 l := by
      ext ω; simp [shift_zero]
    rw [e, setIntegral_congr_fun (g := fun _ => g l) (block_meas 0 l) fun ω hω => by
      dsimp only
      rw [add_zero, (hist_block rfl ω).mpr hω], setIntegral_const]
    rfl
  | succ j ih =>
    set A := shift (-((j + 1 : ℕ):ℤ)) ⁻¹' block 0 l
    let B : Set (ℤ → Bool) := {ω | ω (-(j:ℤ) - 1) = true}
    have mB : MeasurableSet B := meas_site _ _
    have cut (b : Bool) : shift (-(j:ℤ)) ⁻¹' block 0 (b :: l) =
        A ∩ {ω | ω (-(j:ℤ) - 1) = b} := by
      rw [block_cons]
      ext ω
      have e : shift (-1) (shift (-(j:ℤ)) ω) = shift (-((j + 1 : ℕ):ℤ)) ω := by
        funext i; simp only [shift]; congr 1; push_cast; ring
      simp only [A, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, e]
      refine and_congr_right fun _ => ?_
      simp only [shift]
      rw [show (0:ℤ) + -((j + 1 : ℕ):ℤ) = -(j:ℤ) - 1 by push_cast; ring]
    have ig : Integrable (fun ω => g (hist (l.length + (j + 1)) ω)) μ :=
      int_local (recent (l.length + (j + 1))) fun x y e => by rw [hist_congr e]
    have t := ih (true :: l)
    have f := ih (false :: l)
    rw [cut] at t f
    simp only [List.length_cons, show l.length + 1 + j = l.length + (j + 1) by ring] at t f
    rw [← integral_inter_add_sdiff mB ig.integrableOn]
    have e : A \ B = A ∩ {ω | ω (-(j:ℤ) - 1) = false} := by ext; simp [B]
    rw [e, f, t, block_true h, block_false h, RemotePast.mean]
    ring

lemma mean_nil (g : List Bool → ℝ) (j : ℕ) :
    RemotePast.mean (cast μ 0) g [] j = ∫ ω, g (hist j ω) ∂μ := by
  have := h.dpp.prob
  have a := mean_int h g [] j
  have b : block 0 [] = Set.univ := by ext; simp [block, recent, cyl]
  rw [b, Set.preimage_univ, setIntegral_univ, probReal_univ, one_mul] at a
  rw [← a]
  simp

lemma side_gap (ha : 0 < GM s.f) (j : ℕ) :
    (side h ha).gap j = ∫ ω, (pred μ j ω - lower μ (recent j) ω) ∂μ := by
  refine (mean_nil h _ j).trans (integral_congr_ae (.of_forall fun ω => ?_))
  change cast μ 0 (hist j ω) - ⨅ k, cast μ k (hist j ω) = _
  simp only [cast_hist, low_zero, lower_eq h]

end process

namespace Symbol
variable {s : Symbol} {μ : Measure (ℤ → Bool)}

/-- The complementary process is strict as well. -/
theorem strict_swap (h : Strict μ s.kernel) : Strict (μ.map swap) s.dual.kernel where
  dpp := s.swap_dpp h.dpp
  herm := s.dual.kernel_herm
  pos F := by rw [← s.one_sub]; exact h.co F
  co F := by rw [s.dual.one_sub, s.dual_dual]; exact h.pos F

end Symbol

section process
variable {s : Symbol} {μ : Measure (ℤ → Bool)} (h : Strict μ s.kernel)
include h

omit h in
lemma swap_int {g : (ℤ → Bool) → ℝ} (hg : Measurable g) :
    ∫ ω, g ω ∂(μ.map swap) = ∫ ω, g (swap ω) ∂μ :=
  integral_map meas_swap.aemeasurable hg.aestronglyMeasurable

lemma upper_eq (n : ℕ) (ω : ℤ → Bool) :
    lower (μ.map swap) (recent n) (swap ω) = 1 - upper μ (recent n) ω := by
  rw [upper_swap h]; ring

lemma side_gap_swap (hb : 0 < GM s.dual.f) (j : ℕ) :
    (side (Symbol.strict_swap h) hb).gap j = ∫ ω, (upper μ (recent j) ω - pred μ j ω) ∂μ := by
  have h' := Symbol.strict_swap h
  rw [side_gap, swap_int (g := fun ω => pred (μ.map swap) j ω - lower (μ.map swap) (recent j) ω)
    ((pred_meas _ j).sub (lower_meas h' j))]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [pred_swap h, upper_eq h]; ring

lemma pred_int (n : ℕ) : Integrable (pred μ n) μ :=
  have := h.dpp.prob
  int_local (recent n) fun _ _ e => pred_congr e

lemma lower_int (n : ℕ) : Integrable (lower μ (recent n)) μ :=
  have := h.dpp.prob
  int_local (recent n) fun _ _ e => lower_congr h e

lemma upper_int (n : ℕ) : Integrable (upper μ (recent n)) μ :=
  have := h.dpp.prob
  int_local (recent n) fun _ _ e => upper_congr h e

lemma pred_le_upper (n : ℕ) (ω : ℤ → Bool) : pred μ n ω ≤ upper μ (recent n) ω := by
  have := lower_le_pred (Symbol.strict_swap h) n (swap ω)
  rw [upper_eq h, pred_swap h] at this
  linarith

lemma upper_anti (ω : ℤ → Bool) : Antitone fun n => upper μ (recent n) ω := by
  intro m n q
  have := lower_mono (Symbol.strict_swap h) (swap ω) q
  dsimp only at this ⊢
  rw [upper_eq h, upper_eq h] at this
  linarith

lemma upper_le_one (n : ℕ) (ω : ℤ → Bool) : upper μ (recent n) ω ≤ 1 := by
  have := lower_nonneg (Symbol.strict_swap h) n (swap ω)
  rw [upper_eq h] at this
  linarith

lemma spread_gaps (ha : 0 < GM s.f) (hb : 0 < GM s.dual.f) (j : ℕ) :
    (side h ha).gap j + (side (Symbol.strict_swap h) hb).gap j = spread μ j := by
  rw [side_gap, side_gap_swap h]
  refine (integral_add ((pred_int h j).sub (lower_int h j))
    ((upper_int h j).sub (pred_int h j))).symm.trans (integral_congr_ae (.of_forall fun ω => ?_))
  simp only [Pi.sub_apply]; ring

lemma spread_anti : Antitone (spread μ) := by
  intro m n q
  refine integral_mono ((upper_int h n).sub (lower_int h n)) ((upper_int h m).sub (lower_int h m))
    fun ω => ?_
  have a := upper_anti h ω q
  have b := lower_mono h ω q
  dsimp only at a b ⊢
  linarith

lemma word_recent {n : ℕ} (w : Fin n → Bool) :
    wordProb μ w = μ.real {ω | ∀ i : Fin n, ω ((i : ℤ) - n) = w i} := by
  have m : MeasurableSet {ω : ℤ → Bool | ∀ i : Fin n, ω (i : ℤ) = w i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => meas_site _ _
  rw [wordProb, ← s.real_shift h.dpp (-(n:ℤ)) m]
  rfl

lemma ones_run (n : ℕ) : μ.real (ones (recent n)) = runProb μ n true := by
  rw [runProb, word_recent h]
  congr 1
  ext ω
  simp only [ones, mem_recent, Set.mem_ofPred_eq]
  constructor
  · intro q i; exact q _ (by have := i.2; omega)
  · intro q i hi
    have := q ⟨(i + n).toNat, by omega⟩
    simpa [Int.toNat_of_nonneg (show 0 ≤ i + n by omega)] using this

lemma side_radius (ha : 0 < GM s.f) (n : ℕ) : (side h ha).radius n =
    √(Real.log (runProb μ n true / GM s.f ^ n) / (2 * n)) := by
  have : RemotePast.mass (cast μ 0) [] (List.replicate n true) =
      runProb μ n true := by
    rw [mass_word h, List.reverse_replicate, ← ones_run h, block, List.length_replicate, add_zero]
    congr 1
    exact cyl_congr fun i _ => conf_ones n i
  rw [← this]; rfl

omit h in
lemma run_swap (n : ℕ) : runProb (μ.map swap) n true =
    runProb μ n false := by
  have m : MeasurableSet {ω : ℤ → Bool | ∀ i : Fin n, ω (i : ℤ) = true} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => meas_site _ _
  rw [runProb, wordProb, map_measureReal_apply meas_swap m, runProb, wordProb]
  congr 1
  ext ω; simp [swap]

/-- The width bound of Theorem 1. -/
theorem spread_le (ha : 0 < GM s.f) (hb : 0 < GM s.dual.f) {n : ℕ} (hn : 0 < n) :
    spread μ (n - 1) ≤
      √(Real.log (runProb μ n true / GM s.f ^ n) / (2 * n)) +
      √(Real.log (runProb μ n false / GM s.dual.f ^ n) / (2 * n)) := by
  have h' := Symbol.strict_swap h
  have nested : Antitone fun j => (side h ha).gap j + (side h' hb).gap j := by
    simp only [spread_gaps h]; exact spread_anti h
  have := RemotePast.width (side h ha) (side h' hb) nested n hn
  rwa [spread_gaps h, side_radius h, side_radius h', run_swap] at this

lemma ones_lim : Tendsto (fun j => cast μ 0 (List.replicate j true)) atTop (𝓝 (GM s.f)) := by
  refine (run_lim h 0).congr fun j => ?_
  rw [cast, List.length_replicate, add_zero, recent, zero_sub]
  exact given_congr (fun i _ => (conf_ones j i).symm) _

/-- The mean spread tends to zero. -/
theorem spread_lim (ha : 0 < GM s.f) (hb : 0 < GM s.dual.f) :
    Tendsto (spread μ) atTop (𝓝 0) := by
  have h' := Symbol.strict_swap h
  have nested : Antitone fun j => (side h ha).gap j + (side h' hb).gap j := by
    simp only [spread_gaps h]; exact spread_anti h
  have := RemotePast.forgetting (side h ha) (side h' hb) nested (ones_lim h) (ones_lim h')
  simpa only [spread_gaps h] using this

end process
end Past

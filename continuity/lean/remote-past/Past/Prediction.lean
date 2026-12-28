-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Past.Line
import Past.Szego

/-! Predictions given a long run of ones. The infimum over all finite sets of the past is GM f. If
    GM f = 0, forcing ones beyond any finite gap already makes every site of the gap vacant. -/
noncomputable section
namespace Past
open MeasureTheory Filter Topology Finset

variable {s : Symbol} {μ : Measure (ℤ → Bool)}

lemma char_mul (m n : ℤ) :
    AddCircle.fourier m * AddCircle.fourier n = AddCircle.fourier (T := 1) (m + n) := by
  ext t; simp

lemma Symbol.emb_char (s : Symbol) (n : ℤ) (g : C(UnitAddCircle, ℂ)) :
    ‖s.emb (AddCircle.fourier n * g)‖ = ‖s.emb g‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [s.norm_emb, s.norm_emb]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp

/-- The vector of the character e_m in the weighted space. -/
def Symbol.vec (s : Symbol) (m : ℤ) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
  s.emb (AddCircle.fourier m)

/-- Every prediction from ones on finitely many earlier sites is at least GM f. -/
theorem mean_le_given (h : Strict μ s.kernel) {E : Finset ℤ} {i : ℤ} (hE : ∀ m ∈ E, m < i) :
    GM s.f ≤ given μ E (fun _ => true) {i} := by
  obtain ⟨c, -, e⟩ := h.residual (v := s.vec) s.kernel_inner fun q => (hE i q).false
  rw [e]
  let p : C(UnitAddCircle, ℂ) := ∑ m ∈ E, c m • AddCircle.fourier (m - i)
  have hp : p ∈ before := before.sum_mem fun m hm =>
    before.smul_mem _ (char_before (by have := hE m hm; omega))
  have q : s.vec i + ∑ m ∈ E, c m • s.vec m = s.emb (AddCircle.fourier i * (1 + p)) := by
    simp only [Symbol.vec, ← map_smul, ← map_sum, ← map_add]
    congr 1
    rw [mul_add, mul_one, mul_sum]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    rw [mul_smul_comm, char_mul]
    congr 2; ring
  rw [q, s.emb_char]
  exact s.mean_le hp

/-- Elements of the span of the earlier characters bound the prediction from long runs of ones. -/
lemma run_le (h : Strict μ s.kernel) {n i : ℤ} (hi : n ≤ i)
    {y : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} (hy : y ∈ Submodule.span ℂ (s.vec '' Set.Iio n)) :
    ∃ k0 : ℕ, ∀ k ≥ k0, given μ (Ico (n - k) n) (fun _ => true) {i} ≤ ‖s.vec i - y‖ ^ 2 := by
  have form : ∃ k0 : ℕ, ∃ c : ℤ → ℂ, (∀ m, m < n - k0 → c m = 0) ∧
      ∀ k : ℕ, k0 ≤ k → y = ∑ m ∈ Ico (n - k) n, c m • s.vec m := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, hm, rfl⟩ := hy
      have hm : m < n := hm
      refine ⟨(n - m).toNat, fun l => if l = m then 1 else 0, fun l hl => ?_, fun k hk => ?_⟩
      · exact ite_eq_right (by omega)
      · rw [sum_eq_single m]
        · simp
        · intro b _ hb; simp [hb]
        · intro q; exact absurd (mem_Ico.mpr ⟨by omega, hm⟩) q
    | zero => exact ⟨0, 0, by simp, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, c, hc, e⟩ := hy
      obtain ⟨b, d, hd, f⟩ := hz
      refine ⟨max a b, c + d, fun m hm => ?_, fun k hk => ?_⟩
      · have := le_max_left a b; have := le_max_right a b
        simp [hc m (by push_cast at hm; omega), hd m (by push_cast at hm; omega)]
      · rw [e k ((le_max_left a b).trans hk), f k ((le_max_right a b).trans hk),
          ← sum_add_distrib]
        exact sum_congr rfl fun m _ => by simp [add_smul]
    | smul r y _ hy =>
      obtain ⟨a, c, hc, e⟩ := hy
      refine ⟨a, r • c, fun m hm => by simp [hc m hm], fun k hk => ?_⟩
      rw [e k hk, smul_sum]
      exact sum_congr rfl fun m _ => by simp [mul_smul]
  obtain ⟨k0, c, -, e⟩ := form
  refine ⟨k0, fun k hk => ?_⟩
  have := h.given_le_dist (v := s.vec) s.kernel_inner (E := Ico (n - k) n) (i := i)
    (by simp only [mem_Ico, not_and, not_lt]; exact fun _ => hi) (-c)
  convert this using 3
  rw [e k hk, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun m _ => by simp

lemma shift_before {p : C(UnitAddCircle, ℂ)} (hp : p ∈ before) (n : ℤ) :
    s.emb (AddCircle.fourier n * p) ∈ Submodule.span ℂ (s.vec '' Set.Iio n) := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨m, hm, rfl⟩ := h
    have hm : m < 0 := hm
    rw [char_mul]
    exact Submodule.subset_span ⟨n + m, by simpa using hm, rfl⟩
  | zero => simp
  | add p q _ _ hp hq => rw [mul_add, map_add]; exact Submodule.add_mem _ hp hq
  | smul c p _ hp => rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ c hp

lemma exists_near (s : Symbol) (n : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ Submodule.span ℂ (s.vec '' Set.Iio n), ‖s.vec n - y‖ ^ 2 < GM s.f + ε := by
  obtain ⟨p, hp, lt⟩ := s.mean_lt hε
  refine ⟨_, Submodule.neg_mem _ (shift_before (s := s) hp n), ?_⟩
  rw [sub_neg_eq_add, Symbol.vec, ← map_add]
  have : AddCircle.fourier n + AddCircle.fourier n * p = AddCircle.fourier (T := 1) n * (1 + p) := by
    ring
  rwa [this, s.emb_char]

/-- Long runs of ones exhaust the infimum: the prediction tends to GM f. -/
theorem run_lim (h : Strict μ s.kernel) (n : ℤ) :
    Tendsto (fun k : ℕ => given μ (Ico (n - k) n) (fun _ => true) {n}) atTop (𝓝 (GM s.f)) := by
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun k => ha.trans_le ?_, fun a ha => ?_⟩
  · exact mean_le_given h fun m hm => (mem_Ico.mp hm).2
  · obtain ⟨y, hy, lt⟩ := exists_near s n (sub_pos.mpr ha)
    obtain ⟨k0, hk⟩ := run_le h le_rfl hy
    filter_upwards [eventually_ge_atTop k0] with k q
    linarith [hk k q]

/-- With GM f = 0 every character lies in the closed span of the characters before any earlier
    site. -/
lemma mem_closure (h0 : GM s.f = 0) (n : ℤ) (j : ℕ) :
    s.vec (n + j) ∈ (Submodule.span ℂ (s.vec '' Set.Iio n)).topologicalClosure := by
  let S (n : ℤ) := (Submodule.span ℂ (s.vec '' Set.Iio n)).topologicalClosure
  have one (n : ℤ) : s.vec n ∈ S n := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨y, hy, lt⟩ := exists_near s n (pow_pos hε 2)
    rw [h0, zero_add] at lt
    exact ⟨y, hy, by rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2 hε.le lt⟩
  have down (n : ℤ) : S (n + 1) ≤ S n := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rw [Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    rcases (Int.lt_add_one_iff.mp hm).lt_or_eq with q | rfl
    · exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨m, q, rfl⟩)
    · exact one m
  have all (j : ℕ) : S (n + j) ≤ S n := by
    induction j with
    | zero => simp
    | succ j ih => push_cast; rw [← add_assoc]; exact (down _).trans ih
  exact all j (one _)

/-- With GM f = 0 a run of ones makes each later site vacant in the limit, over any gap. -/
theorem gap_lim (h : Strict μ s.kernel) (h0 : GM s.f = 0) {n i : ℤ} (hi : n ≤ i) :
    Tendsto (fun k : ℕ => given μ (Ico (n - k) n) (fun _ => true) {i}) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun k => ha.trans_le (given_nonneg _ _ _),
    fun a ha => ?_⟩
  have := mem_closure h0 n (i - n).toNat
  rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
  obtain ⟨y, hy, lt⟩ := Metric.mem_closure_iff.mp this (√a) (Real.sqrt_pos.mpr ha)
  obtain ⟨k0, hk⟩ := run_le h hi hy
  filter_upwards [eventually_ge_atTop k0] with k q
  refine (hk k q).trans_lt ?_
  rw [dist_eq_norm] at lt
  have := pow_lt_pow_left₀ lt (norm_nonneg _) two_ne_zero
  rwa [Real.sq_sqrt ha.le] at this

/-- The word x on the n most recent sites, continued by ones. -/
def tail (n : ℕ) (x : ℤ → Bool) : ℤ → Bool := fun i => if i < -(n:ℤ) then true else x i

/-- With GM f = 0 the prediction after any fixed recent word, continued by ones, tends to zero. -/
theorem word_lim (h : Strict μ s.kernel) (h0 : GM s.f = 0) (n : ℕ) (x : ℤ → Bool) :
    Tendsto (fun k : ℕ => given μ (recent (n + k)) (tail n x) {0}) atTop (𝓝 0) := by
  have := h.dpp.prob
  let F (k : ℕ) : Finset ℤ := Ico (-(n:ℤ) - k) (-n)
  let g (k : ℕ) (i : ℤ) : ℝ := given μ (F k) (fun _ => true) {i}
  have l1 : Tendsto (fun k => ∑ i ∈ recent n, g k i) atTop (𝓝 0) := by
    have := tendsto_finsetSum (recent n) fun i hi =>
      gap_lim h h0 (n := -(n:ℤ)) (i := i) (mem_Ico.mp hi).1
    simpa using this
  have l0 : Tendsto (fun k => g k 0) atTop (𝓝 0) := gap_lim h h0 (by omega)
  have lim : Tendsto (fun k => g k 0 / (1 - ∑ i ∈ recent n, g k i)) atTop (𝓝 0) := by
    have := l0.div (tendsto_const_nhds.sub l1) (by norm_num : (1:ℝ) - 0 ≠ 0)
    rwa [zero_div] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (.of_forall fun k => given_nonneg _ _ _) ?_
  filter_upwards [l1.eventually_lt_const one_pos] with k hk
  have union : recent (n + k) = F k ∪ recent n := by
    ext i; simp only [recent, F, mem_Ico, mem_union]; push_cast; omega
  let z : ℤ → Bool := fun i => decide (i < -(n:ℤ))
  let T : Finset ℤ := (recent n).filter fun i => x i = true
  have e1 : cyl (recent (n + k)) (fill T z) = cyl (recent (n + k)) (tail n x) := by
    refine cyl_congr fun i hi => ?_
    simp only [fill, T, z, tail, mem_filter]
    by_cases q : i < -(n:ℤ)
    · simp [q]
    · have : i ∈ recent n := by
        simp only [recent, mem_Ico] at hi ⊢; omega
      cases hx : x i <;> simp [q, this]
  have up : given μ (recent (n + k)) (tail n x) {0} ≤ given μ (recent (n + k)) z {0} := by
    have := h.flip (F := recent (n + k)) (E := {0}) (by simp [recent]) z (T := T)
      ((filter_subset _ _).trans (by rw [union]; exact subset_union_right))
    unfold given at this ⊢
    rwa [e1] at this
  refine up.trans ?_
  have e2 : cyl (recent (n + k)) z = cyl (F k) (fun _ => true) ∩ cyl (recent n) fun _ => false := by
    rw [union, cyl_union]
    congr 1
    · exact cyl_congr fun i hi => by simpa [z] using (mem_Ico.mp hi).2
    · exact cyl_congr fun i hi => by simpa [z] using (mem_Ico.mp hi).1
  set A := cyl (F k) (fun _ => true)
  have pA : 0 < μ.real A := h.word_pos _ _
  have gi (i : ℤ) : μ.real (A ∩ {ω | ω i = true}) = g k i * μ.real A := by
    rw [show g k i = _ from given_single _ _ _, div_mul_cancel₀ _ pA.ne']
  have low : μ.real A * (1 - ∑ i ∈ recent n, g k i) ≤ μ.real (cyl (recent (n + k)) z) := by
    have sub : A ⊆ cyl (recent (n + k)) z ∪ ⋃ i ∈ recent n, A ∩ {ω | ω i = true} := by
      intro ω hω
      by_cases q : ∃ i ∈ recent n, ω i = true
      · obtain ⟨i, hi, e⟩ := q
        exact .inr (Set.mem_iUnion₂.mpr ⟨i, hi, hω, e⟩)
      · left
        rw [e2]
        exact ⟨hω, fun i hi => by simpa using fun e => q ⟨i, hi, e⟩⟩
    have a := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le _ _)
    have b := measureReal_biUnion_finset_le (μ := μ) (recent n) fun i => A ∩ {ω | ω i = true}
    simp only [gi, ← sum_mul] at b
    linarith
  have den : 0 < 1 - ∑ i ∈ recent n, g k i := by linarith
  rw [given_single, div_le_div_iff₀ (h.word_pos _ _) den]
  have num : μ.real (cyl (recent (n + k)) z ∩ {ω | ω 0 = true}) ≤ g k 0 * μ.real A := by
    rw [← gi, e2]
    exact measureReal_mono (Set.inter_subset_inter_left _ Set.inter_subset_left)
  have g0 : 0 ≤ g k 0 := given_nonneg _ _ _
  nlinarith [mul_le_mul_of_nonneg_right num den.le, mul_le_mul_of_nonneg_left low g0]

end Past

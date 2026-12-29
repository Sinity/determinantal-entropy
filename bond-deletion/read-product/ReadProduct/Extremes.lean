import ReadProduct.Face
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring

/-!
# An associated Jensen inequality on the closed cube

Maximize the expected test minus a small quadratic penalty at fixed means.
On the positive cube a nonconstant maximizer admits a one-coordinate variation
on two extreme levels. Association controls the first variation of the test,
and the penalty makes the improvement strict. Finally remove the penalty
and the positive lower bound.

Based on the extreme-level proof by OpenAI Codex under Sinity's direction,
following the bounded-reads lemma in *The cost of deleting bonds in planar
percolation*. This module proves the general criterion only.
-/

open Filter Topology

noncomputable section

namespace ReadProduct

variable {ι Ω : Type} [Fintype Ω] {p : Ω → ℝ}

section Direction

private lemma level_nonneg {P : Prop} [Decidable P] {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ if P then x else 0 := by
  split
  · exact hx
  · exact le_rfl

private def mass (p y : Ω → ℝ) (c : ℝ) : ℝ :=
  ∑ s, if y s = c then p s else 0

private lemma mass_pos (hp : ∀ s, 0 < p s) {y : Ω → ℝ} {c : ℝ}
    (hc : ∃ s, y s = c) : 0 < mass p y c := by
  obtain ⟨s, hs⟩ := hc
  refine Finset.sum_pos' (fun t _ => ?_) ⟨s, Finset.mem_univ _, ?_⟩
  · exact level_nonneg (hp t).le
  · simpa only [ite_eq_left hs] using hp s

private lemma sum_level (p y : Ω → ℝ) (c k : ℝ) (f : ℝ → ℝ) :
    (∑ s, p s * (f (y s) * (if y s = c then k else 0))) =
      mass p y c * (f c * k) := by
  rw [mass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : y s = c <;> simp [h]

/-- The usual difference of normalized level indicators multiplied by the
product of the two masses. The scale is positive and avoids any division. -/
private lemma exists_direction [Preorder Ω] (hp : ∀ s, 0 < p s)
    {y : Ω → ℝ} (hy : Monotone y) {a b : ℝ} (hab : a < b)
    (hbox : ∀ s, a ≤ y s ∧ y s ≤ b) (ha : ∃ s, y s = a) (hb : ∃ s, y s = b) :
    ∃ U : Ω → ℝ, Antitone U ∧ (∑ s, p s * U s) = 0 ∧
      (∑ s, p s * (y s * U s)) < 0 ∧
      (∀ s t, y s = y t → U s = U t) ∧
      (∀ s, 0 < U s → y s = a) ∧ (∀ s, U s < 0 → y s = b) := by
  let A := mass p y a
  let B := mass p y b
  have hA : 0 < A := mass_pos hp ha
  have hB : 0 < B := mass_pos hp hb
  let U := fun s => (if y s = a then B else 0) - (if y s = b then A else 0)
  have he (f : ℝ → ℝ) :
      (∑ s, p s * (f (y s) * U s)) = A * B * (f a - f b) := by
    simp only [U, mul_sub, Finset.sum_sub_distrib]
    rw [sum_level, sum_level]
    dsimp [A, B]
    ring
  refine ⟨U, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t hst
    apply sub_le_sub
    · by_cases ht : y t = a
      · have hs := le_antisymm ((hy hst).trans ht.le) (hbox s).1
        simp [ht, hs]
      · rw [ite_eq_right ht]
        exact level_nonneg hB.le
    · by_cases hs : y s = b
      · have ht := le_antisymm (hbox t).2 (hs.ge.trans (hy hst))
        simp [hs, ht]
      · rw [ite_eq_right hs]
        exact level_nonneg hA.le
  · simpa using he (fun _ => 1)
  · rw [show (∑ s, p s * (y s * U s)) = A * B * (a - b) from he id]
    exact mul_neg_of_pos_of_neg (mul_pos hA hB) (sub_neg.mpr hab)
  · intro s t h
    simp only [U, h]
  · intro s hs
    by_contra h
    unfold U at hs
    rw [ite_eq_right h] at hs
    exact (not_lt_of_ge (level_nonneg hA.le)) (sub_pos.mp hs)
  · intro s hs
    by_contra h
    unfold U at hs
    rw [ite_eq_right h] at hs
    exact (not_lt_of_ge (level_nonneg hB.le)) (sub_neg.mp hs)

end Direction

section Variation

private lemma eventually_lines {a b u v : ℝ} (hab : a ≤ b) (heq : a = b → u ≤ v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t * u ≤ b + t * v := by
  rcases hab.eq_or_lt with h | h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact add_le_add h.le (mul_le_mul_of_nonneg_left (heq h) (le_of_lt ht))
  · have line (x w : ℝ) : ContinuousAt (fun t : ℝ => x + t * w) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have hlt := (line a u).eventually_lt (line b v) (by simpa using h)
    exact (hlt.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.le

/-- Finitely many weak inequalities suffice. At a tie we compare velocities,
and each strict inequality persists for small positive times. -/
private lemma eventually_scalar [Preorder Ω] {y U : Ω → ℝ} {a b : ℝ}
    (hy : Monotone y) (hab : a < b) (hbox : ∀ s, a ≤ y s ∧ y s ≤ b)
    (htie : ∀ s t, y s = y t → U s = U t)
    (hpos : ∀ s, 0 < U s → y s = a) (hneg : ∀ s, U s < 0 → y s = b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Monotone (fun s => y s + t * U s) ∧
      ∀ s, a ≤ y s + t * U s ∧ y s + t * U s ≤ b := by
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s r, s ≤ r → y s + t * U s ≤ y r + t * U r := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun r => ?_
    by_cases h : s ≤ r
    · exact (eventually_lines (hy h) (fun e => (htie s r e).le)).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ hsr => (h hsr).elim
  refine (hm.mono fun _ ht _ _ h => ht _ _ h).and (eventually_all.mpr fun s => ?_)
  have ha : a = y s → 0 ≤ U s := fun h =>
    le_of_not_gt fun hu => hab.ne (h.trans (hneg s hu))
  have hb : y s = b → U s ≤ 0 := fun h =>
    le_of_not_gt fun hu => hab.ne ((hpos s hu).symm.trans h)
  simpa only [mul_zero, add_zero] using
    (eventually_lines (hbox s).1 ha).and (eventually_lines (hbox s).2 hb)

variable [DecidableEq ι]

private def vary (Y : Ω → ι → ℝ) (i : ι) (U : Ω → ℝ) (t : ℝ) (s : Ω) : ι → ℝ :=
  Function.update (Y s) i (Y s i + t * U s)

omit [Fintype Ω] in
private lemma vary_zero (Y : Ω → ι → ℝ) (i : ι) (U : Ω → ℝ) : vary Y i U 0 = Y := by
  funext s
  simp [vary]

private def mean (p : Ω → ℝ) (Y : Ω → ι → ℝ) (i : ι) : ℝ := ∑ s, p s * Y s i

private lemma vary_mean (Y : Ω → ι → ℝ) (i : ι) {U : Ω → ℝ}
    (hU : (∑ s, p s * U s) = 0) (t : ℝ) : mean p (vary Y i U t) = mean p Y := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [mean, vary, Function.update_self, mul_add, Finset.sum_add_distrib]
    simp_rw [mul_left_comm (p _) t]
    rw [← Finset.mul_sum, hU, mul_zero, add_zero]
  · simp [mean, vary, Function.update_of_ne h]

variable [Preorder Ω]

private def feasible (p : Ω → ℝ) (δ : ℝ) (m : ι → ℝ) : Set (Ω → ι → ℝ) :=
  Set.Icc (fun _ _ => δ) 1 ∩ {Y | Monotone Y} ∩ {Y | mean p Y = m}

private lemma eventually_feasible {Y : Ω → ι → ℝ} {i : ι} {U : Ω → ℝ}
    {δ a b : ℝ} {m : ι → ℝ} (hY : Y ∈ feasible p δ m)
    (ha : δ ≤ a) (hb : b ≤ 1) (hU : (∑ s, p s * U s) = 0)
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), Monotone (fun s => Y s i + t * U s) ∧
      ∀ s, a ≤ Y s i + t * U s ∧ Y s i + t * U s ≤ b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), vary Y i U t ∈ feasible p δ m := by
  filter_upwards [he] with t ht
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, (vary_mean Y i hU t).trans hY.2⟩
  · intro s j
    by_cases h : j = i
    · subst j
      rw [vary, Function.update_self]
      exact ha.trans (ht.2 s).1
    · rw [vary, Function.update_of_ne h]
      exact hY.1.1.1 s j
  · intro s j
    by_cases h : j = i
    · subst j
      rw [vary, Function.update_self]
      exact (ht.2 s).2.trans hb
    · rw [vary, Function.update_of_ne h]
      exact hY.1.1.2 s j
  · intro s r hsr j
    by_cases h : j = i
    · subst j
      simp only [vary, Function.update_self]
      exact ht.1 hsr
    · simp only [vary, Function.update_of_ne h]
      exact hY.1.2 hsr j

end Variation

section FirstVariation

variable [Fintype ι]

private def penalty (p : Ω → ℝ) (Y : Ω → ι → ℝ) : ℝ :=
  ∑ s, p s * ∑ j, Y s j * Y s j

private def objective (p : Ω → ℝ) (H : (ι → ℝ) → ℝ) (ε : ℝ) (Y : Ω → ι → ℝ) : ℝ :=
  (∑ s, p s * H (Y s)) - ε * penalty p Y

variable [DecidableEq ι]

omit [Fintype Ω] in
private lemma row_deriv (Y : Ω → ι → ℝ) (i : ι) (U : Ω → ℝ) (s : Ω) :
    HasDerivAt (fun t => ∑ j, vary Y i U t s j * vary Y i U t s j)
      (2 * (Y s i * U s)) 0 := by
  let c := ∑ j ∈ Finset.univ.erase i, Y s j * Y s j
  have he (t : ℝ) : (∑ j, vary Y i U t s j * vary Y i U t s j) =
      (Y s i + t * U s) * (Y s i + t * U s) + c := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [vary, Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  simp_rw [he]
  have hl : HasDerivAt (fun t : ℝ => Y s i + t * U s) (U s) 0 :=
    (hasDerivAt_mul_const (x := 0) (U s)).const_add (Y s i)
  simpa only [zero_mul, add_zero, mul_comm (U s) (Y s i), two_mul] using!
    (hl.fun_mul hl).add_const c

private lemma objective_deriv {H g : (ι → ℝ) → ℝ} (p : Ω → ℝ) (ε : ℝ)
    (Y : Ω → ι → ℝ) (i : ι) (U : Ω → ℝ)
    (hd : ∀ s, HasDerivAt (fun t : ℝ => H (Function.update (Y s) i (Y s i + t)))
      (g (Y s)) 0) :
    HasDerivAt (fun t => objective p H ε (vary Y i U t))
      ((∑ s, p s * (g (Y s) * U s)) - ε * (2 * ∑ s, p s * (Y s i * U s))) 0 := by
  have dh : HasDerivAt (fun t => ∑ s, p s * H (vary Y i U t s))
      (∑ s, p s * (g (Y s) * U s)) 0 := by
    refine HasDerivAt.fun_sum (A := fun s t => p s * H (vary Y i U t s)) fun s _ => ?_
    exact ((hd s).comp_of_eq 0 (hasDerivAt_mul_const (x := 0) (U s))
      (zero_mul _).symm).const_mul (p s)
  have dp : HasDerivAt (fun t => penalty p (vary Y i U t))
      (2 * ∑ s, p s * (Y s i * U s)) 0 := by
    rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum
      (A := fun s t => p s * ∑ j, vary Y i U t s j * vary Y i U t s j) fun s _ => ?_
    rw [mul_left_comm 2 (p s)]
    exact (row_deriv Y i U s).const_mul (p s)
  exact dh.sub (dp.const_mul ε)

end FirstVariation

private lemma nonpos_at_right_max {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0)
    (hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ f 0) : d ≤ 0 := by
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [hm, self_mem_nhdsWithin] with t ht ht0
  rw [zero_add, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht0)) (sub_nonpos.mpr ht)

section Optimization

variable [Preorder Ω]

private lemma compact_feasible (p : Ω → ℝ) (δ : ℝ) (m : ι → ℝ) :
    IsCompact (feasible p δ m) := by
  have hm : Continuous (mean (ι := ι) p) := by
    refine continuous_pi fun i => continuous_finsetSum _ fun s _ => ?_
    exact continuous_const.mul ((continuous_apply i).comp (continuous_apply s))
  exact (isCompact_Icc.inter_right isClosed_monotone).inter_right
    (isClosed_eq hm continuous_const)

variable [Fintype ι] {H : (ι → ℝ) → ℝ}

private lemma continuous_objective (p : Ω → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (m : ι → ℝ) (ε : ℝ) (hc : ContinuousOn H (Set.Icc 0 1)) :
    ContinuousOn (objective p H ε) (feasible p δ m) := by
  have hpen : Continuous (penalty (ι := ι) p) := by
    refine continuous_finsetSum _ fun s _ => continuous_const.mul ?_
    refine continuous_finsetSum _ fun j _ => ?_
    have he : Continuous (fun Y : Ω → ι → ℝ => Y s j) :=
      (continuous_apply j).comp (continuous_apply s)
    exact he.mul he
  unfold objective
  refine ContinuousOn.sub ?_ (continuous_const.mul hpen).continuousOn
  refine continuousOn_finsetSum _ fun s _ => continuousOn_const.mul ?_
  exact hc.comp' (continuous_apply s).continuousOn fun Y hY =>
    ⟨fun j => hδ.trans (hY.1.1.1 s j), hY.1.1.2 s⟩

variable [DecidableEq ι]

/-- At the two active levels, association allows the common antitone
comparison to be used in place of the derivative. -/
private lemma no_varying_box
    (hp : ∀ s, 0 < p s)
    (hassoc : ∀ f g : Ω → ℝ, Antitone f → Antitone g →
      (∑ s, p s * f s) * (∑ s, p s * g s) ≤ ∑ s, p s * (f s * g s))
    (hface : FaceTest H) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {Y : Ω → ι → ℝ} {m : ι → ℝ} (hY : Y ∈ feasible p δ m)
    (hmax : IsMaxOn (objective p H ε) (feasible p δ m) Y)
    {a b : ι → ℝ} (hbox : ∀ s, Y s ∈ Set.Icc a b)
    (ha : ∀ i, ∃ s, Y s i = a i) (hb : ∀ i, ∃ s, Y s i = b i) : a = b := by
  have hlo (i : ι) : δ ≤ a i := by
    obtain ⟨s, hs⟩ := ha i
    exact (hY.1.1.1 s i).trans hs.le
  have hhi (i : ι) : b i ≤ 1 := by
    obtain ⟨s, hs⟩ := hb i
    exact hs.ge.trans (hY.1.1.2 s i)
  have hab : a ≤ b := by
    intro i
    obtain ⟨s, hs⟩ := ha i
    exact hs.ge.trans ((hbox s).2 i)
  by_contra hne
  obtain ⟨i, D, g, hi, hD, hd⟩ :=
    hface a b (fun j => hδ.trans_le (hlo j)) hab hhi hne
  have hy : Monotone (fun s => Y s i) := fun _ _ h => hY.1.2 h i
  have hbounds (s : Ω) : a i ≤ Y s i ∧ Y s i ≤ b i :=
    ⟨(hbox s).1 i, (hbox s).2 i⟩
  obtain ⟨U, hanti, hz, hmoment, htie, hpos, hneg⟩ :=
    exists_direction hp hy hi hbounds (ha i) (hb i)
  have hfeas := eventually_feasible hY (hlo i) (hhi i) hz
    (eventually_scalar hy hi hbounds htie hpos hneg)
  have hder := objective_deriv (g := g) p ε Y i U fun s => (hd (Y s) (hbox s)).1
  have hle := nonpos_at_right_max hder (by
    rw [vary_zero]
    exact hfeas.mono fun _ ht => hmax ht)
  have hcomp : Antitone (fun s => D (Y s)) :=
    fun s t hst => hD (hbox s) (hbox t) (hY.1.2 hst)
  have he := hassoc _ _ hcomp hanti
  rw [hz, mul_zero] at he
  have hgain : 0 ≤ ∑ s, p s * (g (Y s) * U s) := by
    refine he.trans (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hp s).le)
    rcases lt_trichotomy (U s) 0 with h | h | h
    · exact mul_le_mul_of_nonpos_right ((hd (Y s) (hbox s)).2.2 (hneg s h)) h.le
    · simp [h]
    · exact mul_le_mul_of_nonneg_right ((hd (Y s) (hbox s)).2.1 (hpos s h)) h.le
  have hcost := mul_neg_of_pos_of_neg hε (mul_neg_of_pos_of_neg zero_lt_two hmoment)
  exact (not_lt_of_ge hle) (sub_pos.mpr (hcost.trans_le hgain))

private lemma penalized_jensen
    (hp : ∀ s, 0 < p s) (hprob : ∑ s, p s = 1)
    (hassoc : ∀ f g : Ω → ℝ, Antitone f → Antitone g →
      (∑ s, p s * f s) * (∑ s, p s * g s) ≤ ∑ s, p s * (f s * g s))
    (hc : ContinuousOn H (Set.Icc 0 1)) (hface : FaceTest H)
    {X : Ω → ι → ℝ} (hX : Monotone X)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hmem : ∀ s i, δ ≤ X s i ∧ X s i ≤ 1) :
    objective p H ε X ≤ objective p H ε (fun _ => mean p X) := by
  have : Nonempty Ω := by
    by_contra hn
    have : IsEmpty Ω := not_nonempty_iff.mp hn
    simp at hprob
  have hx : X ∈ feasible p δ (mean p X) :=
    ⟨⟨⟨fun s i => (hmem s i).1, fun s i => (hmem s i).2⟩, hX⟩, rfl⟩
  obtain ⟨Y, hY, hmax⟩ := (compact_feasible p δ (mean p X)).exists_isMaxOn
    ⟨X, hx⟩ (continuous_objective p hδ.le _ ε hc)
  have ex (i : ι) : ∃ l r : Ω, ∀ s, Y l i ≤ Y s i ∧ Y s i ≤ Y r i := by
    obtain ⟨l, _, hl⟩ :=
      Finset.univ.exists_min_image (fun s => Y s i) Finset.univ_nonempty
    obtain ⟨r, _, hr⟩ :=
      Finset.univ.exists_max_image (fun s => Y s i) Finset.univ_nonempty
    exact ⟨l, r, fun s => ⟨hl s (Finset.mem_univ _), hr s (Finset.mem_univ _)⟩⟩
  choose l r he using ex
  let a := fun i => Y (l i) i
  let b := fun i => Y (r i) i
  have hbox (s : Ω) : Y s ∈ Set.Icc a b :=
    ⟨fun i => (he i s).1, fun i => (he i s).2⟩
  have hab := no_varying_box hp hassoc hface hδ hε hY hmax hbox
    (fun i => ⟨l i, rfl⟩) (fun i => ⟨r i, rfl⟩)
  have hconst (s : Ω) : Y s = a :=
    le_antisymm ((hbox s).2.trans hab.ge) (hbox s).1
  have hm : mean p X = a := by
    rw [← show mean p Y = mean p X from hY.2]
    funext j
    simp only [mean, hconst, ← Finset.sum_mul, hprob, one_mul]
  have hy : Y = fun _ => mean p X := funext fun s => (hconst s).trans hm.symm
  exact (hmax hx).trans_eq (congrArg (objective p H ε) hy)

end Optimization

/-- Both regularizations are removed by this same right-limit argument. -/
private lemma close_at_zero {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (h : ∀ t, 0 < t → t ≤ 1 → f t ≤ g t) :
    f 0 ≤ g 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 :=
    (eventually_mem_nhdsWithin).and
      ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝[Set.Icc (0 : ℝ) 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
      he.mono fun _ ht => ⟨ht.1.le, ht.2⟩⟩
  exact le_of_tendsto_of_tendsto ((hf 0 h0).tendsto.comp ht) ((hg 0 h0).tendsto.comp ht)
    (he.mono fun t ht => h t ht.1 ht.2)

private lemma mean_mem (hp : ∀ s, 0 < p s) (hprob : ∑ s, p s = 1)
    {X : Ω → ι → ℝ} (hmem : ∀ s, X s ∈ Set.Icc 0 1) :
    mean p X ∈ Set.Icc 0 1 := by
  constructor
  · intro i
    exact Finset.sum_nonneg fun s _ => mul_nonneg (hp s).le ((hmem s).1 i)
  · intro i
    exact (Finset.sum_le_sum (s := Finset.univ) (fun s _ =>
      mul_le_of_le_one_right (hp s).le ((hmem s).2 i))).trans_eq hprob

/-- Finite associated Jensen on the closed unit cube. The source order can be
any preorder. The association tests are antitone real functions on the source,
and the random vector is monotone for the pointwise order. -/
theorem associated_jensen [Preorder Ω] [Fintype ι] [DecidableEq ι]
    (hp : ∀ s, 0 < p s) (hprob : ∑ s, p s = 1)
    (hassoc : ∀ f g : Ω → ℝ, Antitone f → Antitone g →
      (∑ s, p s * f s) * (∑ s, p s * g s) ≤ ∑ s, p s * (f s * g s))
    {H : (ι → ℝ) → ℝ} (hc : ContinuousOn H (Set.Icc 0 1)) (hface : FaceTest H)
    {X : Ω → ι → ℝ} (hX : Monotone X) (hmem : ∀ s, X s ∈ Set.Icc 0 1) :
    (∑ s, p s * H (X s)) ≤ H (fun i => ∑ s, p s * X s i) := by
  let Z := fun (δ : ℝ) (s : Ω) (i : ι) => max δ (X s i)
  have hZ (δ : ℝ) : Monotone (Z δ) :=
    fun _ _ h i => max_le_max le_rfl (hX h i)
  have hcube (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (s : Ω) : Z δ s ∈ Set.Icc 0 1 :=
    ⟨fun i => hδ.1.trans (le_max_left _ _), fun i => max_le hδ.2 ((hmem s).2 i)⟩
  have hzero : Z 0 = X := funext fun s => funext fun i => max_eq_right ((hmem s).1 i)
  have hcont (s : Ω) (i : ι) : Continuous (fun t => Z t s i) :=
    continuous_id.max continuous_const
  have hl : ContinuousOn (fun t => ∑ s, p s * H (Z t s)) (Set.Icc 0 1) := by
    refine continuousOn_finsetSum _ fun s _ => continuousOn_const.mul ?_
    exact hc.comp' (continuous_pi (hcont s)).continuousOn fun t ht => hcube t ht s
  have hr : ContinuousOn (fun t => H (mean p (Z t))) (Set.Icc 0 1) := by
    have hm : Continuous (fun t => mean p (Z t)) :=
      continuous_pi fun i =>
        continuous_finsetSum _ fun s _ => continuous_const.mul (hcont s i)
    exact hc.comp' hm.continuousOn fun t ht => mean_mem hp hprob (hcube t ht)
  change (∑ s, p s * H (X s)) ≤ H (mean p X)
  rw [← hzero]
  refine close_at_zero hl hr fun δ hδ hδ' => ?_
  have hobj (Y : Ω → ι → ℝ) :
      ContinuousOn (fun ε => objective p H ε Y) (Set.Icc 0 1) :=
    (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn
  have hpen := close_at_zero (hobj (Z δ)) (hobj (fun _ => mean p (Z δ))) fun ε hε _ =>
    penalized_jensen hp hprob hassoc hc hface (hZ δ) hδ hε
      (fun s i => ⟨le_max_left _ _, max_le hδ' ((hmem s).2 i)⟩)
  simpa only [objective, zero_mul, sub_zero, ← Finset.sum_mul, hprob, one_mul] using hpen

end ReadProduct

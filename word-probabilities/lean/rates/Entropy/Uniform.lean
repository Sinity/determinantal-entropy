import Entropy.Order
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Uniform convergence of all entropy rates on orders bounded away from zero. -/
noncomputable section
namespace Entropy
open Finset Flip Filter Topology MeasureTheory
open Rate (Shift)
open scoped ENNReal symmDiff

lemma modulus_zero : modulus 0 = 0 := by simp [modulus]

lemma modulus_tendsto : Tendsto modulus (𝓝[≥] 0) (𝓝 0) := by
  have c : Continuous fun s : ℝ => 2 * s + 8 * (√s * Real.log √s) ^ 2 := by
    have := Real.continuous_mul_log.comp Real.continuous_sqrt
    exact (continuous_const.mul continuous_id).add (continuous_const.mul (this.pow 2))
  have t := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ici 0))
  simp only [mul_zero, Real.sqrt_zero, zero_mul, zero_pow two_ne_zero, add_zero] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : 0 ≤ s := hs
  rw [modulus, one_div, Real.log_inv, Real.log_sqrt hs, mul_pow, Real.sq_sqrt hs]
  ring

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Entropy per site as a function of the order. -/
def rate (p : (ι → Bool) → ℝ) (q : ℝ≥0∞) : ℝ := renyi q ι p / Fintype.card ι

lemma rate_ren (p : (ι → Bool) → ℝ) {q : ℝ≥0∞} (ht : q ≠ ⊤) (h1 : q ≠ 1) :
    rate p q = H q.toReal p / Fintype.card ι := by
  simp only [rate, renyi, ht, h1, ↓reduceIte, ren]
lemma rate_one (p : (ι → Bool) → ℝ) : rate p 1 = S p / Fintype.card ι := by
  simp [rate, renyi, shan]
lemma rate_top (p : (ι → Bool) → ℝ) : rate p ⊤ = minH p / Fintype.card ι := by
  simp [rate, renyi, mini]

lemma card_pos' : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos

/-- Error away from order one. -/
def away (q r : ℝ) : ℝ :=
  (1 - min q r / max q r) * (1 + |1 - max q r|) * Real.log 2 * |(1 - r)⁻¹| +
    |1 - q| * Real.log 2 * |(1 - q)⁻¹ - (1 - r)⁻¹|

lemma rate_away {p : (ι → Bool) → ℝ} (h : Law p) {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    |H q p / Fintype.card ι - H r p / Fintype.card ι| ≤ away q r := by
  have N := card_pos' (ι := ι)
  have a : |Real.log (Z q p) - Real.log (Z r p)| ≤
      Fintype.card ι * ((1 - min q r / max q r) * (1 + |1 - max q r|) * Real.log 2) := by
    rcases le_total q r with l | l
    · rw [min_eq_left l, max_eq_right l]; exact logZ_change h hq l
    · rw [min_eq_right l, max_eq_left l, abs_sub_comm]; exact logZ_change h hr l
  have b := logZ_bound h hq
  rw [← sub_div, abs_div, abs_of_pos N, div_le_iff₀ N]
  have e : H q p - H r p = (Real.log (Z q p) - Real.log (Z r p)) * (1 - r)⁻¹ +
      Real.log (Z q p) * ((1 - q)⁻¹ - (1 - r)⁻¹) := by
    unfold H; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a' := mul_le_mul_of_nonneg_right a (abs_nonneg (1 - r)⁻¹)
  have b' := mul_le_mul_of_nonneg_right b (abs_nonneg ((1 - q)⁻¹ - (1 - r)⁻¹))
  unfold away
  linarith

lemma away_tendsto {q : ℝ} (hq : 0 < q) (h1 : q ≠ 1) : Tendsto (away q) (𝓝 q) (𝓝 0) := by
  have n : 1 - q ≠ 0 := sub_ne_zero.mpr h1.symm
  have c : ContinuousAt (away q) q := by
    have i : ContinuousAt (fun r : ℝ => (1 - r)⁻¹) q :=
      (continuousAt_const.sub continuousAt_id).inv₀ n
    have mn : ContinuousAt (fun r : ℝ => min q r) q := by fun_prop
    have mx : ContinuousAt (fun r : ℝ => max q r) q := by fun_prop
    have mm : max q q ≠ 0 := by simpa using hq.ne'
    unfold away
    exact (((continuousAt_const.sub (mn.div mx mm)).mul
      (continuousAt_const.add (continuousAt_const.sub mx).abs)).mul continuousAt_const).mul i.abs
      |>.add (continuousAt_const.mul (continuousAt_const.sub i).abs)
  have := c.tendsto
  have z : away q q = 0 := by simp [away, div_self hq.ne']
  rwa [z] at this

end

/-- One modulus serves every finite window at each positive order. -/
theorem equicontinuous {J : Type*} (V : J → Type) [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    [∀ j, Nonempty (V j)] {K : ∀ j, Matrix (V j) (V j) ℂ} (h : ∀ j, Contr (K j)) {q : ℝ≥0∞}
    (hq : q ≠ 0) : EquicontinuousAt (fun j => rate (mass (K j))) q := by
  have dv {N a b c : ℝ} (hN : 0 < N) (h : |a - b| ≤ N * c) : |a / N - b / N| ≤ c := by
    rw [← sub_div, abs_div, abs_of_pos hN, div_le_iff₀ hN]; linarith
  by_cases ht : q = ⊤
  · subst ht
    refine Metric.equicontinuousAt_of_continuity_modulus
      (fun r : ℝ≥0∞ => Real.log 2 * ((r - 1)⁻¹).toReal) ?_ _ ?_
    · have c : Tendsto (fun r : ℝ≥0∞ => ((r - 1)⁻¹).toReal) (𝓝 ⊤) (𝓝 0) := by
        have a : Tendsto (fun r : ℝ≥0∞ => (r - 1)⁻¹) (𝓝 ⊤) (𝓝 (⊤ - 1)⁻¹) :=
          ((ENNReal.continuous_sub_right 1).tendsto ⊤).inv
        have := (ENNReal.tendsto_toReal (by simp : ((⊤ : ℝ≥0∞) - 1)⁻¹ ≠ ⊤)).comp a
        have v : ((⊤ : ℝ≥0∞) - 1)⁻¹ = 0 := by simp
        rw [v, ENNReal.toReal_zero] at this
        exact this
      simpa using c.const_mul (Real.log 2)
    · filter_upwards [lt_mem_nhds (show (1:ℝ≥0∞) < ⊤ from ENNReal.one_lt_top)] with r hr j
      by_cases rt : r = ⊤
      · subst rt; simp
      have r1 : 1 < r.toReal := by
        have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top rt).mpr hr
        simpa using this
      rw [rate_top, rate_ren _ rt hr.ne', dist_comm, Real.dist_eq, ENNReal.toReal_inv,
        ENNReal.toReal_sub_of_le hr.le rt, ENNReal.toReal_one]
      exact dv card_pos' (top_change (h j).law r1)
  by_cases h1 : q = 1
  · subst h1
    refine Metric.equicontinuousAt_of_continuity_modulus
      (fun r : ℝ≥0∞ => modulus |r.toReal - 1|) ?_ _ ?_
    · refine modulus_tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun _ => Set.mem_Ici.mpr (abs_nonneg _)⟩)
      have := ((ENNReal.tendsto_toReal ENNReal.one_ne_top).sub_const 1).abs
      simpa using this
    · have c := ((ENNReal.tendsto_toReal ENNReal.one_ne_top).sub_const 1).abs
      simp only [ENNReal.toReal_one, sub_self, abs_zero] at c
      filter_upwards [c.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
        gt_mem_nhds ENNReal.one_lt_top] with r hr rt j
      by_cases r1 : r = 1
      · subst r1; simp [modulus_zero]
      have r1' : r.toReal ≠ 1 := fun e => r1 (by
        rw [← ENNReal.ofReal_toReal rt.ne, e, ENNReal.ofReal_one])
      rw [rate_one, rate_ren _ rt.ne r1, dist_comm, Real.dist_eq]
      exact dv card_pos' (one_change (h j) r1' hr)
  · have q0 := ENNReal.toReal_pos hq ht
    have q1 : q.toReal ≠ 1 := fun e => h1 (by
      rw [← ENNReal.ofReal_toReal ht, e, ENNReal.ofReal_one])
    have c := ENNReal.tendsto_toReal ht
    refine Metric.equicontinuousAt_of_continuity_modulus (fun r : ℝ≥0∞ => away q.toReal r.toReal)
      ((away_tendsto q0 q1).comp c) _ ?_
    filter_upwards [c.eventually (lt_mem_nhds q0), gt_mem_nhds (lt_top_iff_ne_top.mpr ht),
      isOpen_ne.mem_nhds h1] with r r0 rt r1 j
    rw [rate_ren _ ht h1, rate_ren _ rt.ne r1, Real.dist_eq]
    exact rate_away (h j).law q0 r0

variable {k : ℕ}

lemma Folner.symm {F : ℕ → Finset (Shift k)} (h : Folner F) : IsFolner F := by
  intro u
  have t := (h u).add (h (-u))
  rw [add_zero] at t
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) t
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : (F n).map (Equiv.addRight u).toEmbedding ∆ F n ⊆
      {x ∈ F n | x + u ∉ F n}.map (Equiv.addRight u).toEmbedding ∪ {x ∈ F n | x + -u ∉ F n} := by
    intro y hy
    rcases mem_symmDiff.mp hy with ⟨a, b⟩ | ⟨a, b⟩
    · obtain ⟨x, hx, rfl⟩ := mem_map.mp a
      exact mem_union_left _ (mem_map.mpr ⟨x, mem_filter.mpr ⟨hx, b⟩, rfl⟩)
    · refine mem_union_right _ (mem_filter.mpr ⟨a, fun c => b (mem_map.mpr ⟨_, c, ?_⟩)⟩)
      change y + -u + u = y
      rw [neg_add_cancel_right]
  have := (card_le_card this).trans (card_union_le _ _)
  rw [card_map] at this
  exact_mod_cast this

/-- **Entropy rates, uniform form.** For every measurable symbol with values in [0,1] on a torus of
    any dimension there is one function h of the order such that, along every Folner sequence, the
    normalized Rényi entropies converge to h uniformly on [a,∞] for each a > 0. The limit is
    continuous at every positive order, with an explicit modulus at order one. -/
theorem Symbol.entropy_rate_uniform (s : Symbol k) {μ : Measure (Shift k → Bool)}
    (hμ : IsDPP μ s.kernel) :
    ∃ h : ℝ≥0∞ → ℝ,
      (∀ a : ℝ≥0∞, a ≠ 0 → ∀ F : ℕ → Finset (Shift k), (∀ n, (F n).Nonempty) → IsFolner F →
        TendstoUniformlyOn (fun n q => renyi q (F n) (word μ (F n)) / #(F n)) h atTop
          (Set.Icc a ⊤)) ∧
      ContinuousOn h (Set.Ioi 0) ∧
      ∀ q : ℝ, q ≠ 1 → |q - 1| < 1/2 → |h (ENNReal.ofReal q) - h 1| ≤ modulus |q - 1| := by
  obtain ⟨h, lim⟩ := s.entropy_rate hμ
  have word_rate (F : ℕ → Finset (Shift k)) (n : ℕ) (q : ℝ≥0∞) :
      renyi q (F n) (word μ (F n)) / #(F n) = rate (mass (toep s.coeff (F n))) q := by
    rw [rate, Fintype.card_coe, hμ.word_eq (F n)]; rfl
  have eqc (F : ℕ → Finset (Shift k)) (ne : ∀ n, (F n).Nonempty) {q : ℝ≥0∞} (hq : q ≠ 0) :
      EquicontinuousAt (fun n q => renyi q (F n) (word μ (F n)) / #(F n)) q := by
    have inst : ∀ n, Nonempty (F n) := fun n => (ne n).to_subtype
    rw [show (fun n q => renyi q (F n) (word μ (F n)) / #(F n)) =
      fun n => rate (mass (toep s.coeff (F n))) from funext fun n => funext fun q => word_rate F n q]
    exact equicontinuous (fun n => F n) (fun n => s.contr (F n)) hq
  have uni (a : ℝ≥0∞) (ha : a ≠ 0) (F : ℕ → Finset (Shift k)) (ne : ∀ n, (F n).Nonempty)
      (fol : IsFolner F) : TendstoUniformlyOn
        (fun n q => renyi q (F n) (word μ (F n)) / #(F n)) h atTop (Set.Icc a ⊤) := by
    have pos {q : ℝ≥0∞} (hq : q ∈ Set.Icc a ⊤) : q ≠ 0 :=
      ((pos_iff_ne_zero.mpr ha).trans_le hq.1).ne'
    have := (EquicontinuousOn.tendsto_uniformOnFun_iff_pi' (𝔖 := {Set.Icc a ⊤})
      (F := fun n q => renyi q (F n) (word μ (F n)) / #(F n))
      (by rintro _ rfl; exact isCompact_Icc)
      (by rintro _ rfl q hq; exact (eqc F ne (pos hq)).equicontinuousWithinAt _) atTop h).mpr ?_
    · exact UniformOnFun.tendsto_iff_tendstoUniformlyOn.mp this _ rfl
    · refine tendsto_pi_nhds.mpr fun q => ?_
      obtain ⟨_, rfl, hq⟩ := q.2
      exact lim q.1 (pos hq) F ne fol
  obtain ⟨F, ne, fol⟩ : ∃ F : ℕ → Finset (Shift k), (∀ n, (F n).Nonempty) ∧ IsFolner F :=
    ⟨_, cube_nonempty, cube_folner.symm⟩
  refine ⟨h, uni, fun q hq => ?_, fun q q1 hq => ?_⟩
  · have hq : q ≠ 0 := (Set.mem_Ioi.mp hq).ne'
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨a, a0, aq⟩ := exists_between (pos_iff_ne_zero.mpr hq)
    have nb : Set.Icc a ⊤ ∈ 𝓝 q := by
      filter_upwards [lt_mem_nhds aq] with r hr using ⟨hr.le, le_top⟩
    refine (uni a a0.ne' F ne fol).continuousOn (.of_forall fun n r hr => ?_) |>.continuousAt nb
    exact ((eqc F ne (a0.trans_le hr.1).ne').continuousAt n).continuousWithinAt
  · have q0 : 0 < q := by linarith [(abs_lt.mp hq).1]
    have l := (lim (ENNReal.ofReal q) (by simpa using q0) F ne fol).sub (lim 1 one_ne_zero F ne fol)
    refine le_of_tendsto l.abs (.of_forall fun n => ?_)
    have : Nonempty (F n) := (ne n).to_subtype
    rw [word_rate, word_rate, rate_one, rate_ren _ ENNReal.ofReal_ne_top (by simpa using q1),
      ENNReal.toReal_ofReal q0.le, ← sub_div, abs_div, abs_of_pos (card_pos' (ι := F n)),
      div_le_iff₀ card_pos', mul_comm]
    exact one_change (s.contr (F n)) q1 hq

end Entropy
#print axioms Entropy.Symbol.entropy_rate_uniform

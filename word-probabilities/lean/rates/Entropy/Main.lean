import Entropy.Shannon

/-! Entropy rates of stationary determinantal processes with an arbitrary measurable symbol. -/
noncomputable section
namespace Entropy
open Finset Filter Topology MeasureTheory
open Rate (Shift)
open scoped symmDiff ENNReal
variable {k : ℕ}

/-- Rényi entropy in natural logarithms. Shannon at one, min-entropy at infinity,
    log(∑ p^q)/(1-q) at other finite orders. -/
def renyi (q : ℝ≥0∞) : Func := if q = ⊤ then mini else if q = 1 then shan else ren q.toReal

/-- The kernel fhat(i-j). -/
def Symbol.kernel (s : Symbol k) (i j : Shift k) : ℂ := s.coeff (i - j)

/-- The process exists and its law is determined by the minors. -/
theorem Symbol.process (s : Symbol k) :
    ∃! μ : Measure (Shift k → Bool), IsDPP μ s.kernel := exists_dpp _ s.contr

/-- The process is invariant under translations. -/
theorem Symbol.stationary (s : Symbol k) {μ : Measure (Shift k → Bool)} (h : IsDPP μ s.kernel)
    (u : Shift k) : μ.map (fun ω i => ω (i + u)) = μ := by
  have hm : Measurable fun (ω : Shift k → Bool) (i : Shift k) => ω (i + u) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (i + u)
  haveI := h.prob
  refine s.process.unique ⟨⟨by rw [Measure.map_apply hm .univ]; simp⟩, fun S => ?_⟩ h
  have ms : MeasurableSet {ω : Shift k → Bool | ∀ i ∈ S, ω i = true} := by
    have : {ω : Shift k → Bool | ∀ i ∈ S, ω i = true} =
        ⋂ i ∈ S, (fun ω : Shift k → Bool => ω i) ⁻¹' {true} := by ext; simp
    rw [this]
    exact Finset.measurableSet_biInter S fun i _ =>
      measurable_pi_apply i (measurableSet_singleton _)
  rw [map_measureReal_apply hm ms]
  have e : (fun (ω : Shift k → Bool) (i : Shift k) => ω (i + u)) ⁻¹' {ω | ∀ i ∈ S, ω i = true} =
      {ω | ∀ i ∈ S.map (Equiv.addRight u).toEmbedding, ω i = true} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Finset.mem_map]
    constructor
    · rintro q _ ⟨i, hi, rfl⟩; exact q i hi
    · exact fun q i hi => q _ ⟨i, hi, rfl⟩
  rw [e, h.minors]
  let E : S ≃ (S.map (Equiv.addRight u).toEmbedding : Finset (Shift k)) :=
    S.equivMap (Equiv.addRight u).toEmbedding
  rw [← Matrix.det_submatrix_equiv_self E]
  congr 1
  ext i j
  change s.coeff ((i.1 + u) - (j.1 + u)) = s.coeff (i.1 - j.1)
  rw [add_sub_add_right_eq_sub]

/-- |(F_n + u) △ F_n| / |F_n| → 0 for every u. -/
def IsFolner (F : ℕ → Finset (Shift k)) : Prop :=
  ∀ u : Shift k, Tendsto (fun n =>
    (#((F n).map (Equiv.addRight u).toEmbedding ∆ F n) : ℝ) / #(F n)) atTop (𝓝 0)

lemma IsFolner.folner {F : ℕ → Finset (Shift k)} (h : IsFolner F) : Folner F := by
  intro u
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) (h u)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : #{x ∈ F n | x + u ∉ F n} ≤ #((F n).map (Equiv.addRight u).toEmbedding ∆ F n) := by
    refine card_le_card_of_injOn (fun x => x + u) (fun x hx => ?_)
      (fun a _ b _ e => add_right_cancel e)
    obtain ⟨a, b⟩ := mem_filter.mp hx
    exact mem_symmDiff.mpr (.inl ⟨mem_map.mpr ⟨x, a, rfl⟩, b⟩)
  exact_mod_cast this

/-- **Entropy rates.** For every measurable symbol with values in [0,1] on a torus of any
    dimension there is one function h such that, for each order 0 < q ≤ ∞ and along every
    Folner sequence, the Rényi entropy of the bits in F_n divided by |F_n| tends to h(q). -/
theorem Symbol.entropy_rate (s : Symbol k) {μ : Measure (Shift k → Bool)}
    (hμ : IsDPP μ s.kernel) :
    ∃ h : ℝ≥0∞ → ℝ, ∀ q : ℝ≥0∞, q ≠ 0 → ∀ F : ℕ → Finset (Shift k),
      (∀ n, (F n).Nonempty) → IsFolner F →
      Tendsto (fun n => renyi q (F n) (word μ (F n)) / #(F n)) atTop (𝓝 (h q)) := by
  have w (G : Func) (F : Finset (Shift k)) : G F (word μ F) = ent G s.coeff F := by
    rw [hμ.word_eq F]; rfl
  simp only [w]
  suffices ∀ q : ℝ≥0∞, ∃ L : ℝ, q ≠ 0 → ∀ F : ℕ → Finset (Shift k),
      (∀ n, (F n).Nonempty) → IsFolner F →
      Tendsto (fun n => ent (renyi q) s.coeff (F n) / #(F n)) atTop (𝓝 L) from
    ⟨fun q => (this q).choose, fun q => (this q).choose_spec⟩
  intro q
  by_cases hq : q = 0
  · exact ⟨0, fun h => absurd hq h⟩
  have sm := s.hasSum.summable
  by_cases ht : q = ⊤
  · obtain ⟨L, h, _⟩ := (limit mini_good s.contr sm).exists
    refine ⟨L, fun _ F ne fol => ?_⟩
    simpa only [renyi, if_pos ht] using h F ne fol.folner
  by_cases h1 : q = 1
  · obtain ⟨L, h⟩ := shannon_limit s.contr
    refine ⟨L, fun _ F ne fol => ?_⟩
    simpa only [renyi, if_neg ht, if_pos h1] using h F ne fol.folner
  · have p0 : 0 < q.toReal := ENNReal.toReal_pos hq ht
    have p1 : q.toReal ≠ 1 := fun e => h1 (by
      rw [← ENNReal.ofReal_toReal ht, e, ENNReal.ofReal_one])
    obtain ⟨L, h, _⟩ := (limit (ren_good p0 p1) s.contr sm).exists
    refine ⟨L, fun _ F ne fol => ?_⟩
    simpa only [renyi, if_neg ht, if_neg h1] using h F ne fol.folner

end Entropy
#print axioms Entropy.Symbol.process
#print axioms Entropy.Symbol.stationary
#print axioms Entropy.Symbol.entropy_rate

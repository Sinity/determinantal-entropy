import Entropy

/-! Independent restatement of the entropy rate theorem. The statement of `aligned` uses only
Mathlib and the four definitions below. No definition of the project occurs in it. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal symmDiff

/-- Normalized Haar measure on the torus of dimension k. -/
def haarT (k : ℕ) : Measure (Fin k → AddCircle (1:ℝ)) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

/-- Bits with inclusion probabilities det (∫ f(t) exp(-2πi (i-j)·t) dt). -/
def IsProcess {k : ℕ} (f : (Fin k → AddCircle (1:ℝ)) → ℝ) (μ : Measure ((Fin k → ℤ) → Bool)) :
    Prop :=
  IsProbabilityMeasure μ ∧ ∀ S : Finset (Fin k → ℤ),
    ((μ {ω | ∀ i ∈ S, ω i = true}).toReal : ℂ) =
      Matrix.det (Matrix.of fun i j : S =>
        ∫ t, (∏ l, AddCircle.fourier (-(i.1 l - j.1 l)) (t l)) * (f t : ℂ) ∂haarT k)

/-- Rényi entropy per site of the word on F, natural logarithms. -/
def perSite {V : Type} [DecidableEq V] (μ : Measure (V → Bool)) (F : Finset V) (q : ℝ≥0∞) : ℝ :=
  let p (x : F → Bool) : ℝ := (μ {ω | ∀ i : F, ω i.1 = x i}).toReal
  (if q = ⊤ then -Real.log (Finset.univ.sup' Finset.univ_nonempty p)
   else if q = 1 then -∑ x, p x * Real.log (p x)
   else Real.log (∑ x, p x ^ q.toReal) / (1 - q.toReal)) / F.card

/-- Nonempty finite sets with |(F_n+u) △ F_n| / |F_n| → 0 for all u. -/
def Foelner {k : ℕ} (F : ℕ → Finset (Fin k → ℤ)) : Prop :=
  (∀ n, (F n).Nonempty) ∧ ∀ u, Tendsto (fun n =>
    ((((F n).image (· + u)) ∆ F n).card : ℝ) / (F n).card) atTop (𝓝 0)

lemma perSite_eq {V : Type} [DecidableEq V] (μ : Measure (V → Bool)) (F : Finset V) (q : ℝ≥0∞) :
    perSite μ F q = Entropy.renyi q F (Entropy.word μ F) / F.card := by
  unfold perSite Entropy.renyi
  split_ifs
  · rfl
  · simp only [Entropy.shan, Flip.S, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]; rfl
  · rfl

/-- Theorem 1: existence of the process, one limit curve for all Følner sequences, uniform
convergence on [a,∞], continuity and the bound at order one. -/
theorem aligned {k : ℕ} (f : (Fin k → AddCircle (1:ℝ)) → ℝ) (hf : Measurable f)
    (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ 1) :
    (∃! μ, IsProcess f μ) ∧ ∀ μ, IsProcess f μ → ∃ h : ℝ≥0∞ → ℝ,
      (∀ a : ℝ≥0∞, 0 < a → ∀ F, Foelner F →
        TendstoUniformlyOn (fun n q => perSite μ (F n) q) h atTop (Set.Icc a ⊤)) ∧
      ContinuousOn h (Set.Ioi 0) ∧
      ∀ q : ℝ, 0 < |q - 1| → |q - 1| < 1/2 →
        |h (ENNReal.ofReal q) - h 1| ≤ 2 * |q - 1| * (1 + Real.log (1 / |q - 1|) ^ 2) := by
  let s : Entropy.Symbol k := ⟨f, hf, h0, h1⟩
  have key (μ) : IsProcess f μ ↔ Entropy.IsDPP μ s.kernel :=
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.prob, h.minors⟩⟩
  constructor
  · obtain ⟨μ, a, b⟩ := s.process
    exact ⟨μ, (key μ).mpr a, fun ν hν => b ν ((key ν).mp hν)⟩
  · intro μ hμ
    obtain ⟨h, u, c, m⟩ := s.entropy_rate_uniform ((key μ).mp hμ)
    refine ⟨h, fun a ha F hF => ?_, c, fun q p l => m q (by simpa [sub_eq_zero] using p) l⟩
    simp only [perSite_eq]
    refine u a ha.ne' F hF.1 fun v => ?_
    simp only [Finset.map_eq_image]
    exact hF.2 v

/-- The restriction of the process to 0, 1, 2, ... has the one-sided kernel of the project. -/
lemma restrict (s : Entropy.Symbol 1) {μ : Measure ((Fin 1 → ℤ) → Bool)}
    (d : Entropy.IsDPP μ s.kernel) :
    Entropy.IsDPP (μ.map fun ω (n : ℕ) => ω fun _ => (n : ℤ)) s.oneSided := by
  have hm : Measurable fun (ω : (Fin 1 → ℤ) → Bool) (n : ℕ) => ω fun _ => (n : ℤ) :=
    measurable_pi_iff.mpr fun n => measurable_pi_apply _
  have := d.prob
  let e : ℕ ↪ (Fin 1 → ℤ) := ⟨fun n _ => n, fun a b h => by simpa using congrFun h 0⟩
  refine ⟨⟨by rw [Measure.map_apply hm .univ]; simp⟩, fun S => ?_⟩
  have ms : MeasurableSet {ω : ℕ → Bool | ∀ i ∈ S, ω i = true} := by
    have : {ω : ℕ → Bool | ∀ i ∈ S, ω i = true} =
        ⋂ i ∈ S, (fun ω : ℕ → Bool => ω i) ⁻¹' {true} := by ext; simp
    rw [this]
    exact Finset.measurableSet_biInter S fun i _ => measurable_pi_apply i (measurableSet_singleton _)
  rw [map_measureReal_apply hm ms]
  have a : (fun (ω : (Fin 1 → ℤ) → Bool) (n : ℕ) => ω fun _ => (n : ℤ)) ⁻¹'
      {ω | ∀ i ∈ S, ω i = true} = {ω | ∀ i ∈ S.map e, ω i = true} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.forall_mem_map]
    rfl
  rw [a, d.minors, ← Matrix.det_submatrix_equiv_self (S.equivMap e)]
  rfl

/-- The dimension statement. The metric is 2^(-n) at the first index n = 0, 1, ... of difference. -/
theorem aligned_dimension (f : (Fin 1 → AddCircle (1:ℝ)) → ℝ) (hf : Measurable f)
    (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ 1) (μ) (hμ : IsProcess f μ) :
    let ν : Measure (ℕ → Bool) := μ.map fun ω n => ω fun _ => (n : ℤ)
    ∃ h : ℝ≥0∞ → ℝ,
      (∀ a : ℝ≥0∞, 0 < a → ∀ F, Foelner F →
        TendstoUniformlyOn (fun n q => perSite μ (F n) q) h atTop (Set.Icc a ⊤)) ∧
      ∀ q : ℝ, 1 < q →
        Tendsto (fun r => Real.log (∫ x, (ν {y | PiNat.dist.dist x y ≤ r}).toReal ^ (q - 1) ∂ν) /
          ((q - 1) * Real.log r)) (𝓝[>] 0) (𝓝 (h (ENNReal.ofReal q) / Real.log 2)) := by
  intro ν
  let s : Entropy.Symbol 1 := ⟨f, hf, h0, h1⟩
  have d : Entropy.IsDPP μ s.kernel := ⟨hμ.1, hμ.2⟩
  obtain ⟨h, u, l⟩ := s.rates_and_dimension d (restrict s d)
  refine ⟨h, fun a ha F hF => ?_, fun q hq => (l q hq).1⟩
  simp only [perSite_eq]
  refine u a ha.ne' F hF.1 fun v => ?_
  simp only [Finset.map_eq_image]
  exact hF.2 v
end
#print axioms aligned
#print axioms aligned_dimension

import Density30.Attained
import Mathlib.Probability.ProductMeasure

/-! # Independent thinning

Keep every mark with probability `t`, independently. All conditions survive, and the all-one
probability of a set `S` is multiplied by `t ^ |S|`. So every density below `M k` occurs. -/

open MeasureTheory ProbabilityTheory
open Renewal (mom ones translate measurableSet_ones)

namespace Density30

universe u

/-- One coin with probability `t` of `true`. -/
noncomputable def coin (t : ℝ) : Measure Bool :=
  ENNReal.ofReal t • Measure.dirac true + ENNReal.ofReal (1 - t) • Measure.dirac false

theorem coin_true (t : ℝ) : coin t {true} = ENNReal.ofReal t := by
  simp [coin]

theorem coin_probability {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : IsProbabilityMeasure (coin t) := by
  constructor
  simp only [coin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

/-- Independent coins at all sites. -/
noncomputable def coins (t : ℝ) : Measure (ℤ → Bool) := Measure.infinitePi fun _ => coin t

theorem coins_ones {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (S : Finset ℤ) :
    coins t (ones S) = ENNReal.ofReal (t ^ S.card) := by
  have := coin_probability h0 h1
  have e : (ones S : Set (ℤ → Bool)) = Set.pi S fun _ => {true} := by
    ext x; simp [ones, Set.mem_pi]
  rw [coins, e, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
  simp [coin_true, ENNReal.ofReal_pow h0]

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {X : ℤ → Ω → Bool} {μ : Measure Ω}

/-- The thinned process, on the product of the original space with the coins. -/
def thin (X : ℤ → Ω → Bool) (i : ℤ) (ω : Ω × (ℤ → Bool)) : Bool := X i ω.1 && ω.2 i

theorem measurable_thin (h : ∀ i, Measurable (X i)) (i : ℤ) : Measurable (thin X i) := by
  have : Measurable fun q : Bool × Bool => q.1 && q.2 := measurable_of_finite _
  exact this.comp (((h i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem mom_thin [IsProbabilityMeasure μ] {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (S : Finset ℤ) :
    mom (thin X) (μ.prod (coins t)) S = mom X μ S * t ^ S.card := by
  have := coin_probability h0 h1
  have : IsProbabilityMeasure (coins t) := by unfold coins; infer_instance
  have e : {ω : Ω × (ℤ → Bool) | ∀ i ∈ S, thin X i ω = true} =
      {ω | ∀ i ∈ S, X i ω = true} ×ˢ (ones S : Set (ℤ → Bool)) := by
    ext ω
    simp only [thin, Bool.and_eq_true, Set.mem_ofPred_eq, Set.mem_prod, ones]
    exact ⟨fun H => ⟨fun i hi => (H i hi).1, fun i hi => (H i hi).2⟩,
      fun H i hi => ⟨H.1 i hi, H.2 i hi⟩⟩
  unfold mom Measure.real
  rw [e, Measure.prod_prod, coins_ones h0 h1, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg h0 _)]

theorem HardCore.thin (h : HardCore k X μ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    HardCore k (thin X) (μ.prod (coins t)) := by
  have := h.probability
  have := coin_probability h0 h1
  have : IsProbabilityMeasure (coins t) := by unfold coins; infer_instance
  refine .of_mom (measurable_thin h.measurable) (fun s S => ?_) (fun i => ?_) (fun S T d => ?_)
  · rw [mom_thin h0 h1, mom_thin h0 h1, h.mom_translate, translate, Finset.card_map]
  · rw [mom_thin h0 h1, h.mom_adjacent (i := i) (by simp) (by simp), zero_mul]
  · have : Disjoint S T := Finset.disjoint_left.mpr fun i hs ht => by
      have := d i hs i ht
      simp at this
      omega
    rw [mom_thin h0 h1, mom_thin h0 h1, mom_thin h0 h1, h.mom_union d,
      Finset.card_union_of_disjoint this, pow_add]
    ring

/-- Every smaller density occurs, on a law in the same universe. -/
theorem densities_lower {p q : ℝ} (hp : p ∈ densities.{u} k) (h0 : 0 ≤ q) (hq : q ≤ p) :
    q ∈ densities.{u} k := by
  obtain ⟨P, hP, rfl⟩ := mem_densities_iff.mp hp
  have := hP.probability
  rcases eq_or_lt_of_le (h0.trans hq) with e | pos
  · rwa [le_antisymm hq (e.symm.trans_le h0)]
  · have t0 := div_nonneg h0 pos.le
    have t1 := (div_le_one pos).mpr hq
    have h := (HardCore.thin hP t0 t1).law
    have := mem_densities_of_law.{u} h.1
    rw [h.2, mom_thin t0 t1, Finset.card_singleton, pow_one, mul_div_cancel₀ _ pos.ne'] at this
    exact this

/-- The densities at range `k` are exactly the numbers from zero to `M k`. -/
theorem densities_eq_Icc (k : ℕ) : densities.{u} k = Set.Icc 0 (M k) := by
  ext p
  constructor
  · intro hp
    refine ⟨?_, (isGreatest_M k).2 hp⟩
    obtain ⟨_, _, _, _, _, rfl⟩ := hp
    exact measureReal_nonneg
  · exact fun h => densities_lower (isGreatest_M k).1 h.1 h.2

end Density30

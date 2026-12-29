-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Prediction.Condition

/-! The spaces 𝓤(B) of the paper before closure: products of the weight √((1-f)/f) with
    trigonometric polynomials supported on B. The spaces of the complementary symbol are 𝓥(A). -/
noncomputable section
namespace Prediction
open MeasureTheory Filter Topology Finset UnitAddTorus
open scoped ComplexConjugate InnerProductSpace ENNReal

variable {d : ℕ}

/-! ### Multiplication by continuous functions -/

lemma cm_memLp (g : C(Torus d, ℂ)) (u : L2 d) : MemLp (fun t => g t * u t) 2 volume :=
  (Lp.memLp u).of_le_mul (g.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (c := ‖g‖) (.of_forall fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm t) (norm_nonneg _))

/-- The product of a continuous function and a square integrable function. -/
def cm (g : C(Torus d, ℂ)) (u : L2 d) : L2 d := (cm_memLp g u).toLp _

lemma cm_ae (g : C(Torus d, ℂ)) (u : L2 d) : cm g u =ᵐ[volume] fun t => g t * u t :=
  (cm_memLp g u).coeFn_toLp

lemma eq_of_ae {u v : L2 d} {φ : Torus d → ℂ} (h : u =ᵐ[volume] φ) (h' : v =ᵐ[volume] φ) : u = v :=
  Lp.ext (h.trans h'.symm)

/-- Multiplication by the character e_a does not change distances. -/
lemma cm_dist (a : Site d) (u v : L2 d) : ‖cm (mFourier a) u - cm (mFourier a) v‖ = ‖u - v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_int, norm_int]
  refine integral_congr_ae ?_
  filter_upwards [cm_ae (mFourier a) u, cm_ae (mFourier a) v, Lp.coeFn_sub u v,
    Lp.coeFn_sub (cm (mFourier a) u) (cm (mFourier a) v)] with t p q r w
  rw [r, w, Pi.sub_apply, Pi.sub_apply, p, q, ← mul_sub, norm_mul, norm_char, one_mul]

lemma cm_chr (a j : Site d) : cm (mFourier a) (chr j) = chr (j + a) := by
  refine eq_of_ae (φ := mFourier (j + a)) ?_ (chr_ae _)
  filter_upwards [cm_ae (mFourier a) (chr j), chr_ae j] with t p q
  rw [p, q, mFourier_add]; ring

/-! ### Weighted polynomials -/

namespace Symbol
variable (s : Symbol d)

lemma wt_meas : Measurable s.wt := ((measurable_const.sub s.meas).div s.meas).sqrt

/-- The vector w is the weight √((1-f)/f) times the polynomial with coefficients c. -/
def Is (w : L2 d) (c : Site d →₀ ℂ) : Prop := w =ᵐ[volume] fun t => (s.wt t : ℂ) * trig c t

variable {s}

lemma Is.add {u v : L2 d} {c e : Site d →₀ ℂ} (h : s.Is u c) (h' : s.Is v e) :
    s.Is (u + v) (c + e) := by
  filter_upwards [h, h', Lp.coeFn_add u v] with t p q r
  rw [r, Pi.add_apply, p, q, trig_add]; ring

lemma Is.smul {u : L2 d} {c : Site d →₀ ℂ} (a : ℂ) (h : s.Is u c) : s.Is (a • u) (a • c) := by
  filter_upwards [h, Lp.coeFn_smul a u] with t p q
  rw [q, Pi.smul_apply, p, trig_smul, smul_eq_mul]; ring

lemma Is.sub {u v : L2 d} {c e : Site d →₀ ℂ} (h : s.Is u c) (h' : s.Is v e) :
    s.Is (u - v) (c - e) := by
  filter_upwards [h, h', Lp.coeFn_sub u v] with t p q r
  rw [r, Pi.sub_apply, p, q, trig_sub]; ring

lemma Is.zero : s.Is 0 0 := by
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Torus d))] with t p
  rw [p, trig_zero, mul_zero]; rfl

/-- Translation of coefficients. -/
def trans (a : Site d) (c : Site d →₀ ℂ) : Site d →₀ ℂ := c.embDomain (addRightEmbedding a)

lemma trans_apply (a : Site d) (c : Site d →₀ ℂ) (k : Site d) : trans a c (k + a) = c k :=
  Finsupp.embDomain_apply_self (addRightEmbedding a) c k

lemma trans_ne {a : Site d} {c : Site d →₀ ℂ} {k : Site d} (h : trans a c k ≠ 0) : c (k - a) ≠ 0 := by
  rwa [← trans_apply a c, sub_add_cancel]

lemma trig_trans (a : Site d) (c : Site d →₀ ℂ) (t : Torus d) :
    trig (trans a c) t = mFourier a t * trig c t := by
  rw [trig, trans, Finsupp.sum_embDomain, trig, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun k _ => ?_
  rw [addRightEmbedding_apply, mFourier_add]; ring

lemma Is.trans {u : L2 d} {c : Site d →₀ ℂ} (a : Site d) (h : s.Is u c) :
    s.Is (cm (mFourier a) u) (Symbol.trans a c) := by
  filter_upwards [h, cm_ae (mFourier a) u] with t p q
  rw [q, p, trig_trans]; ring

lemma wt_mul {t : Torus d} (h : 0 < s.f t ∧ s.f t < 1) : s.wt t * s.dual.wt t = 1 := by
  have q : 0 < 1 - s.f t := sub_pos.mpr h.2
  rw [wt, wt, dual_f, sub_sub_cancel, ← Real.sqrt_mul (div_pos q h.1).le, div_mul_div_cancel₀ h.1.ne',
    div_self q.ne', Real.sqrt_one]

lemma wt_pos {t : Torus d} (h : 0 < s.f t ∧ s.f t < 1) : 0 < s.wt t :=
  Real.sqrt_pos.mpr (div_pos (sub_pos.mpr h.2) h.1)

/-- The weights of f and 1 - f cancel. -/
lemma pairing (hr : ∀ᵐ t, 0 < s.f t ∧ s.f t < 1) {u v : L2 d} {c e : Site d →₀ ℂ} (h : s.Is u c)
    (h' : s.dual.Is v e) : ⟪u, v⟫_ℂ = ∑ k ∈ c.support, conj (c k) * e k := by
  have a : ⟪u, v⟫_ℂ = ∫ t, conj (trig c t) * trig e t := by
    rw [inner_int]
    refine integral_congr_ae ?_
    filter_upwards [h, h', hr] with t p q r
    have m : (s.wt t : ℂ) * s.dual.wt t = 1 := by exact_mod_cast wt_mul r
    rw [p, q, map_mul, Complex.conj_ofReal]
    linear_combination conj (trig c t) * trig e t * m
  have b (t : Torus d) : conj (trig c t) * trig e t =
      ∑ k ∈ c.support, conj (c k) * (mFourier (-k) t * trig e t) := by
    rw [trig, Finsupp.sum, map_sum, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, mFourier_neg]; ring
  have i (k : Site d) : Integrable (fun t => mFourier (-k) t * trig e t) :=
    int_cont (mFourier (-k) * poly e)
  rw [a]
  simp only [b]
  rw [integral_finsetSum _ fun k _ => (i k).const_mul _]
  exact sum_congr rfl fun k _ => by rw [integral_const_mul, coeff_trig]

variable (s)

/-- The space 𝓤(B) of the paper before closure. -/
def weighted (B : Set (Site d)) : Submodule ℂ (L2 d) where
  carrier := {v | ∃ c : Site d →₀ ℂ, (∀ k, c k ≠ 0 → k ∈ B) ∧ s.Is v c}
  add_mem' := by
    rintro u v ⟨c, hc, hu⟩ ⟨e, he, hv⟩
    refine ⟨c + e, fun k hk => ?_, hu.add hv⟩
    by_contra q
    have a : c k = 0 := by_contra fun r => q (hc k r)
    have b : e k = 0 := by_contra fun r => q (he k r)
    exact hk (by simp [a, b])
  zero_mem' := ⟨0, fun k hk => absurd rfl hk, Is.zero⟩
  smul_mem' := by
    rintro a u ⟨c, hc, hu⟩
    exact ⟨a • c, fun k hk => hc k fun q => hk (by simp [q]), hu.smul a⟩

/-- The site j has an admissible polynomial with support in B normalized at j. -/
def Usable (B : Set (Site d)) (j : Site d) : Prop :=
  ∃ w c, s.Is w c ∧ (∀ k, c k ≠ 0 → k ∈ B) ∧ c j = 1

variable {s}

lemma weighted_mono {B B' : Set (Site d)} (h : B ⊆ B') : s.weighted B ≤ s.weighted B' :=
  fun _ ⟨c, hc, hv⟩ => ⟨c, fun k hk => h (hc k hk), hv⟩

lemma weighted_orth (hr : ∀ᵐ t, 0 < s.f t ∧ s.f t < 1) {A B : Set (Site d)} (hd : Disjoint A B)
    {u v : L2 d} (hu : u ∈ s.weighted B) (hv : v ∈ s.dual.weighted A) : ⟪u, v⟫_ℂ = 0 := by
  obtain ⟨c, hc, hu⟩ := hu
  obtain ⟨e, he, hv⟩ := hv
  rw [pairing hr hu hv]
  refine sum_eq_zero fun k hk => ?_
  have : e k = 0 := by_contra fun q =>
    Set.disjoint_left.mp hd (he k q) (hc k (Finsupp.mem_support_iff.mp hk))
  rw [this, mul_zero]

end Symbol

/-- An admissible polynomial gives a weighted vector. -/
lemma Plus.vector {s : Symbol d} (h : Plus s) : ∃ c : Site d →₀ ℂ, c ≠ 0 ∧ ∃ w : L2 d, s.Is w c := by
  obtain ⟨c, hc, fin⟩ := h
  have m : AEStronglyMeasurable (fun t => (s.wt t : ℂ) * trig c t) volume :=
    ((Complex.measurable_ofReal.comp s.wt_meas).mul (trig_cont c).measurable).aestronglyMeasurable
  have l : MemLp (fun t => (s.wt t : ℂ) * trig c t) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm m).mpr ⟨(m.norm.pow 2), ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) fin
    filter_upwards [Plus.pos ⟨c, hc, fin⟩] with t p
    rw [Real.eNorm_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_div_of_pos p]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Symbol.wt,
      Real.sq_sqrt (div_nonneg (show 0 ≤ 1 - s.f t from s.dual.nonneg t) p.le), div_mul_eq_mul_div]
    gcongr
    exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (s.nonneg t))
  exact ⟨c, hc, l.toLp _, l.coeFn_toLp⟩

/-- The products of an admissible vector with trigonometric polynomials are dense. -/
theorem dense_of_vector {s : Symbol d} (hr : ∀ᵐ t, 0 < s.f t ∧ s.f t < 1) {c : Site d →₀ ℂ} (hc : c ≠ 0)
    {w : L2 d} (hw : s.Is w c) (x : L2 d) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Site d →₀ ℂ, ‖x - cm (poly a) w‖ < ε := by
  let M : Submodule ℂ (L2 d) :=
    { carrier := {v | ∃ a, v = cm (poly a) w}
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        refine ⟨a + b, eq_of_ae (φ := fun t => trig (a + b) t * w t) ?_ (cm_ae _ _)⟩
        filter_upwards [cm_ae (poly a) w, cm_ae (poly b) w, Lp.coeFn_add (cm (poly a) w) (cm (poly b) w)]
          with t p q r
        rw [r, Pi.add_apply, p, q, trig_add, add_mul]; rfl
      zero_mem' := by
        refine ⟨0, eq_of_ae (φ := fun t => trig 0 t * w t) ?_ (cm_ae _ _)⟩
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Torus d))] with t p
        rw [p, trig_zero, zero_mul]; rfl
      smul_mem' := by
        rintro b _ ⟨a, rfl⟩
        refine ⟨b • a, eq_of_ae (φ := fun t => trig (b • a) t * w t) ?_ (cm_ae _ _)⟩
        filter_upwards [cm_ae (poly a) w, Lp.coeFn_smul b (cm (poly a) w)] with t p q
        rw [q, Pi.smul_apply, p, trig_smul, smul_eq_mul, mul_assoc]; rfl }
  have top : M.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    have int : Integrable (fun t => conj (y t) * w t) volume := by
      have := L2.integrable_inner (𝕜 := ℂ) y w
      exact this.congr (.of_forall fun t => by simp only [RCLike.inner_apply, mul_comm])
    have z := ae_zero_of_coeff int fun k => by
      have := (Submodule.mem_orthogonal' _ _).mp hy _ ⟨Finsupp.single k 1, rfl⟩
      rw [inner_int] at this
      rw [← this]
      refine integral_congr_ae ?_
      filter_upwards [cm_ae (poly (Finsupp.single k 1)) w] with t p
      rw [p]
      change _ = conj (y t) * (trig _ t * w t)
      rw [trig_single]; ring
    refine Lp.ext ?_
    filter_upwards [z, hw, trig_ne hc, hr, Lp.coeFn_zero ℂ 2 (volume : Measure (Torus d))] with t p q r a b
    rw [b]
    have n : w t ≠ 0 := by
      rw [q]
      exact mul_ne_zero (by exact_mod_cast (Symbol.wt_pos a).ne') r
    simpa using (mul_eq_zero.mp p).resolve_right n
  have : x ∈ M.topologicalClosure := by rw [top]; trivial
  obtain ⟨_, ⟨a, rfl⟩, lt⟩ := Metric.mem_closure_iff.mp this ε hε
  exact ⟨a, by rwa [dist_eq_norm] at lt⟩

end Prediction

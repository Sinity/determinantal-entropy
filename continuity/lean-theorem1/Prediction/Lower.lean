-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Prediction.Symbol

/-! A lower bound for every finite prediction. Let p be a trigonometric polynomial with p̂(0) = 1 and
    finite energy ∫ |p|² (1-f)/f, and let the observed word be zero on all other frequencies of p.
    Then the probability of a one at the origin is at least 1/(1 + energy). This is the part of
    Lemma 8 of the paper that the proof of Theorem 1 uses. -/
noncomputable section
namespace Prediction
open MeasureTheory Finset UnitAddTorus
open Matrix hiding row
open scoped ComplexOrder ComplexConjugate InnerProductSpace

section gram
variable {V : Type} [DecidableEq V] {μ : Measure (V → Bool)} {K : V → V → ℂ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : V → H}

/-- After any word x on F some vector r = v i + ∑ c m • v m has inner product c m with v m at each zero
    of the word, 0 at each one, and P(i is occupied | x) at i. -/
theorem Strict.predictor (h : Strict μ K) (hv : ∀ i j, K i j = ⟪v i, v j⟫_ℂ) (F : Finset V)
    (x : V → Bool) {i : V} (hi : i ∉ F) :
    ∃ c : V → ℂ, (∀ m ∈ F, ⟪v m, v i + ∑ m ∈ F, c m • v m⟫_ℂ = if x m then 0 else c m) ∧
      ⟪v i, v i + ∑ m ∈ F, c m • v m⟫_ℂ = given μ F x {i} := by
  set A : Matrix F F ℂ := core K (Subtype.val : F → V) fun a => x a with hA
  have p0 : 0 < μ.real (cyl F x) := h.word_pos _ _
  have hu : IsUnit A.det := by
    refine isUnit_iff_ne_zero.mpr fun q => pattern_ne (h.pos F) (h.co F) (fun a => x a) ?_
    rw [pattern_eq, det_mul]
    refine mul_eq_zero_of_right _ ?_
    exact q
  let k : F → ℂ := fun b => K b.1 i
  let d : F → ℂ := A⁻¹ *ᵥ k
  let c : V → ℂ := fun m => if hm : m ∈ F then -d ⟨m, hm⟩ else 0
  have cd (a : F) : c a.1 = -d a := by simp [c]
  have hc : v i + ∑ m ∈ F, c m • v m = v i - ∑ a : F, d a • v a.1 := by
    rw [sub_eq_add_neg, ← sum_neg_distrib, ← sum_coe_sort F]
    congr 1
    exact sum_congr rfl fun a _ => by rw [cd, neg_smul]
  have hd : A *ᵥ d = k := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]
  refine ⟨c, fun m hm => ?_, ?_⟩
  · have e := congrFun hd ⟨m, hm⟩
    rw [hc, inner_sub_right, inner_sum]
    simp only [inner_smul_right, ← hv]
    rw [show K m i = k ⟨m, hm⟩ from rfl, ← e, hA, core, sub_mulVec, Pi.sub_apply, mulVec_diagonal,
      mulVec, dotProduct]
    have : c m = -d ⟨m, hm⟩ := cd ⟨m, hm⟩
    rw [this]
    simp only [of_apply, mul_comm (d _)]
    cases x m <;> simp
  · have one := ones_after h.herm h.dpp F x (u := fun _ : Unit => i) (fun _ _ _ => rfl) (fun _ => hi) p0.ne'
    have one : (μ.real (cyl F x ∩ {ω | ω i = true}) : ℂ) =
        μ.real (cyl F x) * after K (Subtype.val : F → V) (fun a => x a) i i := by simpa using one
    have g : (given μ F x {i} : ℂ) = after K (Subtype.val : F → V) (fun a => x a) i i := by
      rw [given_single, Complex.ofReal_div, one, mul_div_cancel_left₀]
      exact_mod_cast p0.ne'
    rw [g, hc, inner_sub_right, inner_sum, after, hv]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [inner_smul_right, ← hv, mul_comm]
    simp only [d, mulVec, dotProduct, mul_sum, k, mul_assoc]
    rfl

end gram

variable {d : ℕ}

lemma inner_int (u v : L2 d) : ⟪u, v⟫_ℂ = ∫ t, conj (u t) * v t := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun t => by simp only [RCLike.inner_apply, mul_comm])

lemma norm_int (u : L2 d) : ‖u‖ ^ 2 = ∫ t, ‖u t‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have := inner_int u u
  rw [inner_self_eq_norm_sq_to_K] at this
  push_cast
  refine this.trans (integral_congr_ae (.of_forall fun t => ?_))
  exact Complex.conj_mul' _

lemma sq_int (u : L2 d) : Integrable fun t => ‖u t‖ ^ 2 :=
  (Lp.memLp u).integrable_norm_pow two_ne_zero

/-- The character e_k as a vector of L². -/
def chr (k : Site d) : L2 d := mFourierLp 2 k

lemma chr_ae (k : Site d) : chr k =ᵐ[volume] mFourier k := coeFn_mFourierLp 2 k

lemma chr_orth : Orthonormal ℂ (chr : Site d → L2 d) := orthonormal_mFourier

namespace Symbol
variable (s : Symbol d)

lemma root_memLp (u : L2 d) : MemLp (fun t => (√(s.f t) : ℂ) * u t) 2 volume := by
  refine (Lp.memLp u).mono
    ((Complex.measurable_ofReal.comp s.meas.sqrt).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (.of_forall fun t => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr (s.le_one t))

/-- Multiplication by √f on L². -/
def root (u : L2 d) : L2 d := (s.root_memLp u).toLp _

lemma root_ae (u : L2 d) : s.root u =ᵐ[volume] fun t => (√(s.f t) : ℂ) * u t :=
  (s.root_memLp u).coeFn_toLp

lemma root_inner (k : Site d) (u : L2 d) : ⟪s.vec k, u⟫_ℂ = ⟪chr k, s.root u⟫_ℂ := by
  rw [inner_int, inner_int]
  refine integral_congr_ae ?_
  filter_upwards [s.emb_ae (mFourier k), s.root_ae u, chr_ae k] with t a b c
  rw [b, c, vec, a, map_mul, Complex.conj_ofReal]; ring

lemma root_norm (u : L2 d) : ‖s.root u‖ ^ 2 + ‖s.dual.root u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [norm_int, norm_int, norm_int, ← integral_add (sq_int _) (sq_int _)]
  refine integral_congr_ae ?_
  filter_upwards [s.root_ae u, s.dual.root_ae u] with t a b
  have e := Real.sq_sqrt (s.dual.nonneg t)
  rw [a, b]
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (s.nonneg t), e]
  rw [dual_f]; ring

/-- The weight √((1-f)/f), the square root of the odds of a zero. -/
def wt (t : Torus d) : ℝ := √((1 - s.f t) / s.f t)

lemma dual_kernel_inner (i j : Site d) :
    ⟪s.dual.vec i, s.dual.vec j⟫_ℂ = (if i = j then 1 else 0) - ⟪s.vec i, s.vec j⟫_ℂ := by
  rw [← kernel_inner, ← kernel_inner, kernel_dual]

/-- **Lower bound.** The polynomial p has the coefficients c, and w is the vector √((1-f)/f) p. -/
theorem lower_bound {μ : Measure (Site d → Bool)} (h : Strict μ s.kernel)
    (pos : ∀ᵐ t, 0 < s.f t) {c : Site d →₀ ℂ} (c0 : c 0 = 1) {w : L2 d}
    (hw : w =ᵐ[volume] fun t => (s.wt t : ℂ) * trig c t) {F : Finset (Site d)} (hF : 0 ∉ F)
    {x : Site d → Bool} (hx : ∀ k, c k ≠ 0 → k ≠ 0 → k ∈ F ∧ x k = false) :
    1 / (1 + ‖w‖ ^ 2) ≤ given μ F x {0} := by
  obtain ⟨e, he, h0⟩ := h.predictor (v := s.vec) s.kernel_inner F x hF
  set q := given μ F x {0}
  let g : C(Torus d, ℂ) := mFourier 0 + ∑ m ∈ F, e m • mFourier m
  have hr (s : Symbol d) : s.emb g = s.vec 0 + ∑ m ∈ F, e m • s.vec m := by
    simp only [g, map_add, map_sum, map_smul]; rfl
  rw [← hr s] at he h0
  set r := s.emb g
  let Z := F.filter fun m => x m = false
  have q0 : 0 < q := h.given_pos (by simpa using hF) x
  -- the length of r
  have r2 : ‖r‖ ^ 2 = q + ∑ m ∈ Z, ‖e m‖ ^ 2 := by
    apply Complex.ofReal_injective
    have a : ((‖r‖ ^ 2 : ℝ) : ℂ) = ⟪r, r⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [a]
    nth_rewrite 1 [show r = s.vec 0 + ∑ m ∈ F, e m • s.vec m from hr s]
    rw [inner_add_left, h0, sum_inner, Complex.ofReal_add, Complex.ofReal_sum, sum_filter]
    congr 1
    refine sum_congr rfl fun m hm => ?_
    rw [inner_smul_left, he m hm]
    cases x m
    · simp [Complex.conj_mul']
    · simp
  -- Bessel's inequality for √f r
  have bessel : q ^ 2 + ∑ m ∈ Z, ‖e m‖ ^ 2 ≤ ‖s.root r‖ ^ 2 := by
    have b := (chr_orth (d := d)).sum_inner_products_le (s.root r) (s := insert 0 F)
    simp only [← s.root_inner] at b
    rw [sum_insert hF, h0] at b
    refine le_trans (le_of_eq ?_) b
    rw [sum_filter]
    congr 1
    · rw [Complex.norm_real, Real.norm_of_nonneg q0.le]
    · refine sum_congr rfl fun m hm => ?_
      rw [he m hm]
      cases x m <;> simp
  have z2 : ‖s.dual.root r‖ ^ 2 ≤ q - q ^ 2 := by
    have := s.root_norm r
    linarith
  -- the pairing with p
  have pair : ⟪w, s.dual.root r⟫_ℂ = ((1 - q : ℝ) : ℂ) := by
    have a : ⟪w, s.dual.root r⟫_ℂ = ⟪s.dual.emb (poly c), s.dual.emb g⟫_ℂ := by
      rw [inner_int, inner_emb]
      refine integral_congr_ae ?_
      filter_upwards [hw, s.dual.root_ae r, s.emb_ae g, pos] with t a b a' p
      rw [a, b, a', map_mul, Complex.conj_ofReal]
      have m : (s.wt t : ℂ) * (√(s.dual.f t) * √(s.f t)) = s.dual.f t := by
        norm_cast
        have n : 0 ≤ 1 - s.f t := s.dual.nonneg t
        rw [wt, dual_f, ← Real.sqrt_mul n, ← Real.sqrt_mul (div_nonneg n p.le), show (1 - s.f t) / s.f t * ((1 - s.f t) * s.f t) = (1 - s.f t) ^ 2 by field_simp]
        exact Real.sqrt_sq (s.dual.nonneg t)
      rw [← m]
      change _ = conj (trig c t) * g t * _
      ring
    have b (k : Site d) (hk : c k ≠ 0) : ⟪s.dual.vec k, s.dual.emb g⟫_ℂ = if k = 0 then ((1 - q : ℝ) : ℂ) else 0 := by
      have a : ⟪s.dual.vec k, s.dual.emb g⟫_ℂ =
          ((if k = 0 then 1 else 0) + ∑ m ∈ F, e m * if k = m then 1 else 0) - ⟪s.vec k, r⟫_ℂ := by
        rw [hr s.dual, show r = _ from hr s, inner_add_right, inner_add_right, inner_sum, inner_sum]
        simp only [inner_smul_right, dual_kernel_inner, mul_sub, sum_sub_distrib]
        ring
      rw [a]
      by_cases k0 : k = 0
      · subst k0
        rw [h0, sum_eq_zero fun m hm => ?_]
        · simp
        · rw [ite_eq_right fun q : 0 = m => hF (q ▸ hm), mul_zero]
      · obtain ⟨kF, kx⟩ := hx k hk k0
        rw [he k kF, kx]
        simp [k0, kF]
    rw [a, emb_poly, Finsupp.sum, sum_inner]
    have c0' : (0 : Site d) ∈ c.support := by simp [c0]
    rw [sum_eq_single 0]
    · rw [inner_smul_left, b 0 (by simp [c0]), c0]; simp
    · intro k hk k0
      rw [inner_smul_left, b k (Finsupp.mem_support_iff.mp hk), ite_eq_right k0, mul_zero]
    · exact fun q => absurd c0' q
  have cs := norm_inner_le_norm (𝕜 := ℂ) w (s.dual.root r)
  rw [pair, Complex.norm_real] at cs
  have q1 : q ≤ 1 := h.given_le_one _ _ _
  rw [Real.norm_of_nonneg (sub_nonneg.mpr q1)] at cs
  have sq : (1 - q) ^ 2 ≤ ‖w‖ ^ 2 * (q - q ^ 2) := by
    refine (pow_le_pow_left₀ (sub_nonneg.mpr q1) cs 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left z2 (sq_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  rcases q1.eq_or_lt with e1 | lt
  · rw [e1]; nlinarith [sq_nonneg ‖w‖]
  · have : (1 - q) * (1 - q) ≤ (‖w‖ ^ 2 * q) * (1 - q) := by nlinarith
    have := le_of_mul_le_mul_right this (sub_pos.mpr lt)
    linarith

end Symbol
end Prediction

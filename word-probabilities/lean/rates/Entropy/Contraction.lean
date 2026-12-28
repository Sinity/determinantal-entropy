import Entropy.Flip
import Entropy.Rate
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Positive contractions. The noisy pattern matrix is bounded below by the noise level,
    and every word has nonnegative mass. -/
noncomputable section
namespace Entropy
open Finset Flip
open Matrix hiding row
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hermitian with 0 ≤ K ≤ 1. -/
structure Contr (K : Matrix ι ι ℂ) : Prop where
  pos : K.PosSemidef
  co : (1 - K).PosSemidef

def nsq (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

lemma nsq_dot (v : ι → ℂ) : star v ⬝ᵥ v = (nsq v : ℂ) := by
  simp only [dotProduct, nsq, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  exact sum_congr rfl fun i _ => Complex.conj_mul' (v i)

lemma nsq_norm (v : ι → ℂ) : nsq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

lemma Contr.prod_pos {K : Matrix ι ι ℂ} (h : Contr K) : (K * (1 - K)).PosSemidef := by
  have e : K * (1 - K) = Kᴴ * (1 - K) * K + (1 - K)ᴴ * K * (1 - K) := by
    rw [h.pos.isHermitian.eq, h.co.isHermitian.eq]; noncomm_ring
  rw [e]
  exact (h.co.conjTranspose_mul_mul_same K).add (h.pos.conjTranspose_mul_mul_same (1 - K))

/-- 2K - 1 does not increase length. -/
lemma Contr.reflect {K : Matrix ι ι ℂ} (h : Contr K) (v : ι → ℂ) :
    nsq (((2 : ℂ) • K - 1) *ᵥ v) ≤ nsq v := by
  set S := (2 : ℂ) • K - 1
  have hS : Sᴴ = S := by simp [S, h.pos.isHermitian.eq]
  have hq : S * S = 1 - (4 : ℂ) • (K * (1 - K)) := by
    simp only [S, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_sub,
      smul_smul]
    module
  have hn := h.prod_pos.dotProduct_mulVec_nonneg v
  have e : (nsq (S *ᵥ v) : ℂ) = nsq v - 4 * (star v ⬝ᵥ ((K * (1 - K)) *ᵥ v)) := by
    rw [← nsq_dot, star_mulVec, hS, ← dotProduct_mulVec, mulVec_mulVec, hq, sub_mulVec,
      one_mulVec, dotProduct_sub, nsq_dot, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have r := congrArg Complex.re e
  have hr := (Complex.nonneg_iff.mp hn).1
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero] at r
  linarith

def sgn (b : Bool) : ℂ := if b then 1 else -1

lemma pattern_mulVec (K : Matrix ι ι ℂ) (d : ℝ) (x : ι → Bool) (v : ι → ℂ) (i : ι) :
    2 * (pattern (noisy d K) x *ᵥ v) i =
      v i + sgn (x i) * ((1 - 2 * d) * (((2 : ℂ) • K - 1) *ᵥ v) i) := by
  have e : (pattern (noisy d K) x *ᵥ v) i = row (noisy d K) i (x i) ⬝ᵥ v := rfl
  have h1 : (1 : Matrix ι ι ℂ) i ⬝ᵥ v = v i := congrFun (one_mulVec v) i
  have h2 : (noisy d K) i ⬝ᵥ v = d * v i + (1 - 2 * d) * (K *ᵥ v) i := by
    change (noisy d K *ᵥ v) i = _
    simp [noisy, add_mulVec, smul_mulVec]
  have h3 : (((2 : ℂ) • K - 1) *ᵥ v) i = 2 * (K *ᵥ v) i - v i := by
    simp [sub_mulVec, smul_mulVec]
  rw [e, h3]
  cases x i
  · simp only [row, sgn, Bool.false_eq_true, if_false, sub_dotProduct, h1, h2]; ring
  · simp only [row, sgn, if_true, h2]; ring

/-- Inverse bound for the noisy pattern matrix. -/
theorem Contr.lower {K : Matrix ι ι ℂ} (h : Contr K) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2)
    (x : ι → Bool) (v : ι → ℂ) :
    d ^ 2 * nsq v ≤ nsq (pattern (noisy d K) x *ᵥ v) := by
  set w := pattern (noisy d K) x *ᵥ v
  let u : ι → ℂ := fun i => sgn (x i) * (((2 : ℂ) • K - 1) *ᵥ v) i
  have hu : nsq u ≤ nsq v := by
    refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_) (h.reflect v)
    have : ‖sgn (x i)‖ = 1 := by cases x i <;> simp [sgn]
    simp [u, this]
  have e : (WithLp.toLp 2 v : EuclideanSpace ℂ ι) =
      (2 : ℂ) • WithLp.toLp 2 w - ((1 - 2 * d : ℝ) : ℂ) • WithLp.toLp 2 u := by
    ext i
    have := pattern_mulVec K d x v i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, u]
    push_cast
    linear_combination -this
  rw [nsq_norm, nsq_norm] at hu ⊢
  have hu' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hu
  have t := norm_sub_le ((2 : ℂ) • (WithLp.toLp 2 w : EuclideanSpace ℂ ι))
    (((1 - 2 * d : ℝ) : ℂ) • WithLp.toLp 2 u)
  rw [← e, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    Complex.norm_ofNat] at t
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  have := mul_le_mul_of_nonneg_left hu' (show 0 ≤ 1 - 2 * d by linarith)
  linarith

theorem Contr.det_ne {K : Matrix ι ι ℂ} (h : Contr K) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2)
    (x : ι → Bool) : (pattern (noisy d K) x).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, e⟩ := exists_mulVec_eq_zero_iff.mpr h0
  have := h.lower hd hd' x v
  rw [e] at this
  have z : nsq (0 : ι → ℂ) = 0 := by simp [nsq]
  rw [z] at this
  have p : 0 < nsq v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact sum_pos' (fun _ _ => by positivity) ⟨i, mem_univ _, by
      have : 0 < ‖v i‖ := norm_pos_iff.mpr hi
      positivity⟩
  nlinarith [mul_pos (pow_pos hd 2) p]

lemma herm_det {M : Matrix ι ι ℂ} (h : M.IsHermitian) : M.det.im = 0 := by
  have := congrArg det h.eq
  rw [det_conjTranspose] at this
  exact Complex.conj_eq_iff_im.mp this

/-- Pattern determinants of a Hermitian matrix are real. -/
lemma pattern_real {K : Matrix ι ι ℂ} (h : K.IsHermitian) (x : ι → Bool) :
    (pattern K x).det.im = 0 := by
  let D : Matrix ι ι ℂ := diagonal fun i => sgn (x i)
  let E : Matrix ι ι ℂ := diagonal fun i => if x i then 0 else 1
  have e : pattern K x = D * (K - E) := by
    ext i j
    rw [diagonal_mul]
    change row K i (x i) j = _
    simp only [sub_apply, E, diagonal_apply, sgn, row]
    by_cases hij : i = j
    · subst hij; cases hx : x i <;> simp [hx]
    · cases x i <;> simp [hij]
  have hD : D.IsHermitian := by
    refine isHermitian_diagonal_of_self_adjoint _ ?_
    ext i; cases hi : x i <;> simp [sgn, hi]
  have hE : E.IsHermitian := by
    refine isHermitian_diagonal_of_self_adjoint _ ?_
    ext i; cases hi : x i <;> simp [hi]
  rw [e, det_mul, Complex.mul_im, herm_det hD, herm_det (h.sub hE)]
  simp

lemma Contr.mix {K L : Matrix ι ι ℂ} (hK : Contr K) (hL : Contr L) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : Contr ((1 - t : ℂ) • L + (t : ℂ) • K) := by
  have a : (0 : ℂ) ≤ t := by exact_mod_cast h0
  have b : (0 : ℂ) ≤ 1 - t := by
    have : (0 : ℝ) ≤ 1 - t := by linarith
    exact_mod_cast this
  refine ⟨(hL.pos.smul b).add (hK.pos.smul a), ?_⟩
  have e : 1 - ((1 - t : ℂ) • L + (t : ℂ) • K) = (1 - t : ℂ) • (1 - L) + (t : ℂ) • (1 - K) := by
    module
  rw [e]
  exact (hL.co.smul b).add (hK.co.smul a)

lemma Contr.half : Contr ((1/2 : ℂ) • (1 : Matrix ι ι ℂ)) := by
  have p : (0 : ℂ) ≤ 1/2 := by
    rw [Complex.nonneg_iff]; norm_num
  refine ⟨PosSemidef.one.smul p, ?_⟩
  have : (1 : Matrix ι ι ℂ) - (1/2 : ℂ) • 1 = (1/2 : ℂ) • 1 := by module
  rw [this]; exact PosSemidef.one.smul p

lemma continuous_pattern_det {X : Type*} [TopologicalSpace X] {K : X → Matrix ι ι ℂ}
    (h : Continuous K) (x : ι → Bool) : Continuous fun t => mass (K t) x := by
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_matrix fun i j => ?_
  change Continuous fun t => row (K t) i (x i) j
  cases x i
  · exact (continuous_const (y := (1 : Matrix ι ι ℂ) i j)).sub (h.matrix_elem i j)
  · simpa [row] using h.matrix_elem i j

lemma noisy_herm {K : Matrix ι ι ℂ} (h : K.IsHermitian) (d : ℝ) : (noisy d K).IsHermitian := by
  unfold Matrix.IsHermitian noisy
  simp [h.eq]

lemma Contr.mass_ne {K : Matrix ι ι ℂ} (h : Contr K) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2)
    (x : ι → Bool) : mass (noisy d K) x ≠ 0 := fun h0 =>
  h.det_ne hd hd' x (Complex.ext h0 (pattern_real (noisy_herm h.pos.isHermitian d) x))

lemma continuous_noisy (d : ℝ) : Continuous (noisy (ι := ι) d) := by
  unfold noisy; fun_prop

theorem Contr.mass_pos {K : Matrix ι ι ℂ} (h : Contr K) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2)
    (x : ι → Bool) : 0 < mass (noisy d K) x := by
  let J : ℝ → Matrix ι ι ℂ := fun t => (1 - t : ℂ) • ((1/2 : ℂ) • 1) + (t : ℂ) • K
  have hc : Continuous fun t => mass (noisy d (J t)) x :=
    continuous_pattern_det ((continuous_noisy d).comp (by unfold J; fun_prop)) x
  have h0 : 0 < mass (noisy d (J 0)) x := by
    have e : pattern (noisy d (J 0)) x = (1/2 : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j
      change row _ i (x i) j = _
      by_cases hij : i = j
      · subst hij; cases x i <;> simp [row, noisy, J] <;> ring
      · cases x i <;> simp [row, noisy, J, hij]
    rw [mass, e, det_smul, det_one, mul_one]
    have : ((1/2 : ℂ) ^ Fintype.card ι) = (((1/2 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]; positivity
  have h1 : J 1 = K := by simp [J]
  by_contra! hn
  rw [← h1] at hn
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc' (zero_le_one (α := ℝ)) hc.continuousOn ⟨hn, h0.le⟩
  exact (h.mix Contr.half ht.1 ht.2).mass_ne hd hd' x e

theorem Contr.mass_nonneg {K : Matrix ι ι ℂ} (h : Contr K) (x : ι → Bool) : 0 ≤ mass K x := by
  have hc : Continuous fun d : ℝ => mass (noisy d K) x :=
    continuous_pattern_det (by unfold noisy; fun_prop) x
  have e : noisy 0 K = K := by simp [noisy]
  have ht : Filter.Tendsto (fun d : ℝ => mass (noisy d K) x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (mass K x)) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [e] at this
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with d hd
  exact (h.mass_pos hd.1 hd.2.le x).le

theorem Contr.law {K : Matrix ι ι ℂ} (h : Contr K) : Law (mass K) := massLaw h.mass_nonneg

end Entropy

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace FLQ
set_option maxRecDepth 4096
open MeasureTheory Matrix
abbrev Torus := AddCircle (1 : ℝ)
local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

def q : ℝ := 101 / 100

lemma clearOrder {x : ℝ} (hx : 0 ≤ x) : (x ^ q) ^ (100 : ℕ) = x ^ (101 : ℕ) := by
  rw [← Real.rpow_mul_natCast hx, show q * ↑(100 : ℕ) = ↑(101 : ℕ) by norm_num [q],
    Real.rpow_natCast]

lemma lower {x y : ℝ} (hx : 0 ≤ x) (h : y ^ 100 < x ^ 101) : y < x ^ q :=
  lt_of_pow_lt_pow_left₀ 100 (Real.rpow_nonneg hx _) (by rwa [clearOrder hx])

lemma upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 101 < y ^ 100) : x ^ q < y :=
  lt_of_pow_lt_pow_left₀ 100 hy (by rwa [clearOrder hx])

theorem certificate :
    (25/16 : ℝ)^q + 2*(15/16 : ℝ)^q + (9/16 : ℝ)^q + 1/1000000 <
    (621/400 : ℝ)^q + 2*(379/400 : ℝ)^q + (221/400 : ℝ)^q := by
  have a : (155934396/100000000 : ℝ) < (621/400 : ℝ)^q := lower (by norm_num) (by norm_num)
  have b : (94698916/100000000 : ℝ) < (379/400 : ℝ)^q := lower (by norm_num) (by norm_num)
  have c : (54923171/100000000 : ℝ) < (221/400 : ℝ)^q := lower (by norm_num) (by norm_num)
  have d : (25/16 : ℝ)^q < 156948882/100000000 := upper (by norm_num) (by norm_num) (by norm_num)
  have e : (15/16 : ℝ)^q < 93689515/100000000 := upper (by norm_num) (by norm_num) (by norm_num)
  have f : (9/16 : ℝ)^q < 55927287/100000000 := upper (by norm_num) (by norm_num) (by norm_num)
  linarith only [a,b,c,d,e,f]

def h (t : Torus) : ℝ := 1/4 + (AddCircle.fourier 1 t).re / 5

lemma range_h (t : Torus) : 1/20 ≤ h t ∧ h t ≤ 9/20 := by
  have u := Complex.abs_re_le_norm (AddCircle.fourier 1 t)
  rw [AddCircle.fourier_apply, Circle.norm_coe, abs_le] at u
  unfold h
  rw [AddCircle.fourier_apply]
  constructor <;> linarith

def coeff (f : Torus → ℝ) := AddCircle.fourierCoeff (fun t => (f t : ℂ))

lemma modes (n : ℤ) : coeff h n =
    (1/4 : ℂ) * Pi.single (M := fun _ : ℤ => ℂ) (0 : ℤ) (1 : ℂ) n +
    1/10 * Pi.single (M := fun _ : ℤ => ℂ) (1 : ℤ) (1 : ℂ) n +
    1/10 * Pi.single (M := fun _ : ℤ => ℂ) (-1 : ℤ) (1 : ℂ) n := by
  let m (c : ℂ) (k : ℤ) := fun t : Torus => c * AddCircle.fourier k t
  have im (c k) : Integrable (m c k) AddCircle.haarAddCircle :=
    ((continuous_const (y := c)).mul (AddCircle.fourier k).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm : (fun t => (h t : ℂ)) = m (1/4) 0 + m (1/10) 1 + m (1/10) (-1) := by
    funext t
    simp only [Pi.add_apply, m, AddCircle.fourier_zero, AddCircle.fourier_neg, h]
    apply Complex.ext <;> simp [-AddCircle.fourier_apply]
    ring
  unfold coeff
  rw [hm, AddCircle.fourierCoeff_add ((im _ _).add (im _ _)) (im _ _), AddCircle.fourierCoeff_add (im _ _) (im _ _)]
  simp only [Pi.add_apply, m, AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_fourier]

#print axioms certificate

lemma cosine (x : ℝ) : h (x : Torus) = 1/4 + Real.cos (2 * Real.pi * x) / 5 := by
  rw [h, AddCircle.fourier_coe_apply, Complex.exp_re]
  simp

lemma data_h : coeff h 0 = 1/4 ∧ coeff h (-1) = 1/10 ∧ coeff h 1 = 1/10 := by
  norm_num [modes, Pi.single_apply]

def oneDet (f : Torus → ℝ) (s : ℝ) : ℂ :=
  det ((1 : Matrix (Fin 1) (Fin 1) ℂ) + diagonal ![(s : ℂ)] * !![coeff f 0])

def twoDet (f : Torus → ℝ) (s t : ℝ) : ℂ :=
  det ((1 : Matrix (Fin 2) (Fin 2) ℂ) + diagonal ![(s : ℂ), (t : ℂ)] *
    !![coeff f 0, coeff f (-1); coeff f 1, coeff f 0])

lemma single (s : ℝ) : oneDet h s = ((1 + s/4 : ℝ) : ℂ) := by
  simp [oneDet, diagonal_mul, data_h.1]
  ring

lemma pair (s t : ℝ) : twoDet h s t =
    (((1+s/4)*(1+t/4)-s*t/100 : ℝ) : ℂ) := by
  simp [twoDet, det_fin_two, diagonal_mul, data_h.1, data_h.2.1, data_h.2.2]
  ring

/-- All six inputs to real exponentiation are strictly positive real determinants. -/
theorem positive :
    (∀ s : ℝ, s = 1 ∨ s = -1 → ∃ x : ℝ, 0 < x ∧ oneDet h s = ↑x) ∧
    (∀ s t : ℝ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
      ∃ x : ℝ, 0 < x ∧ twoDet h s t = ↑x) := by
  constructor
  · intro s hs
    refine ⟨_, ?_, single s⟩
    rcases hs with rfl | rfl <;> norm_num
  · intro s t hs ht
    refine ⟨_, ?_, pair s t⟩
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num

def sigma1 (f : Torus → ℝ) (r : ℝ) :=
  ((oneDet f 1).re ^ r + (oneDet f (-1)).re ^ r) / 2

def sigma2 (f : Torus → ℝ) (r : ℝ) :=
  ((twoDet f 1 1).re ^ r + (twoDet f 1 (-1)).re ^ r +
   (twoDet f (-1) 1).re ^ r + (twoDet f (-1) (-1)).re ^ r) / 4

lemma independent : sigma1 h q * sigma1 h q =
    ((25/16 : ℝ)^q + 2*(15/16 : ℝ)^q + (9/16 : ℝ)^q)/4 := by
  norm_num [sigma1, single]
  have prod (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : (x*y)^q = x^q * y^q := Real.mul_rpow hx hy
  rw [show (25/16 : ℝ) = 5/4 * (5/4) by norm_num,
      show (15/16 : ℝ) = 5/4 * (3/4) by norm_num,
      show (9/16 : ℝ) = 3/4 * (3/4) by norm_num,
      prod (5/4) (5/4) (by norm_num) (by norm_num), prod (5/4) (3/4) (by norm_num) (by norm_num),
      prod (3/4) (3/4) (by norm_num) (by norm_num)]
  ring

theorem counterexample :
    Continuous h ∧ (∀ t, 0 ≤ h t ∧ h t ≤ 1) ∧
    (∀ x : ℝ, h (x : Torus) = 1/4 + Real.cos (2 * Real.pi * x) / 5) ∧
    q = 101/100 ∧ 1 < q ∧ sigma1 h q * sigma1 h q + 1/4000000 < sigma2 h q := by
  refine ⟨continuous_const.add (((AddCircle.fourier 1).continuous.re).div_const _),
    fun t => ?_, cosine, rfl, by norm_num [q], ?_⟩
  · constructor <;> linarith [range_h t]
  · rw [independent]
    norm_num [sigma2, pair]
    linarith only [certificate]

#check counterexample
#print axioms positive
#print axioms modes
#print axioms counterexample
end FLQ

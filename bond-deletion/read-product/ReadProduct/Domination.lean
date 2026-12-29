import ReadProduct.Iteration

/-!
# Bounded reads on finite inputs

Finite-input form of Lemma (D) in *The cost of deleting bonds in planar
percolation*. The alternative proof via the two extreme levels and the Lean
formalization are by OpenAI Codex under Sinity's direction.

Block `b` has state space `Ω b` and mass function `p b`. A configuration `x`
has joint mass `q x`. The finite set `A x` records exactly the events that
occur. Both sides of the comparison are sums against explicit laws, and
increasing tests may take negative values.
-/

namespace ReadProduct
open Finset

variable {B ι : Type} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]
  {Ω : B → Type} [∀ b, Fintype (Ω b)] [∀ b, Preorder (Ω b)]

omit [∀ b, Preorder (Ω b)] in
/-- Both tables in the comparison are probability laws. The biases stay
in the closed interval, including on null and certain events. -/
theorem probability_tables
    (p : (b : B) → Ω b → ℝ) (q : (∀ b, Ω b) → ℝ)
    (hp : ∀ b t, 0 ≤ p b t) (hprob : ∀ b, ∑ t, p b t = 1)
    (hindep : ∀ x, q x = ∏ b, p b (x b))
    (A : (∀ b, Ω b) → Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (bias : ι → ℝ) (hbias : ∀ i, bias i = (∑ x, q x * (if i ∈ A x then 1 else 0)) ^ w i) :
    (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1) ∧ bias ∈ Set.Icc 0 1 ∧
    (∀ t : Finset ι, 0 ≤ ∏ i, if i ∈ t then bias i else 1 - bias i) ∧
    (∑ t : Finset ι, ∏ i, if i ∈ t then bias i else 1 - bias i) = 1 := by
  have hq (x) : 0 ≤ q x := by rw [hindep]; exact prod_nonneg fun b _ => hp b (x b)
  have htotal : ∑ x, q x = 1 := by simp only [hindep]; exact product_total hprob
  let m (i : ι) := ∑ x, q x * (if i ∈ A x then 1 else 0)
  have hm : m ∈ Set.Icc 0 1 := by
    constructor
    · intro i
      exact sum_nonneg fun x _ => mul_nonneg (hq x) (by split <;> simp)
    · intro i
      refine le_trans ?_ htotal.le
      exact sum_le_sum fun x _ => mul_le_of_le_one_right (hq x) (by split <;> simp)
  have hb : bias ∈ Set.Icc 0 1 := by
    rw [funext hbias]
    exact pow_mem_cube hw hm
  refine ⟨hq, htotal, hb, fun t => bitMass_nonneg univ t hb, ?_⟩
  simpa only [powerset_univ, bitMass] using bitMass_sum univ bias


/-- Independent associated blocks give product domination for every increasing
test. Only the readers of a given block share its budget. Positivity suffices
for an event reading no blocks, whose indicator is constant. -/
theorem weighted_domination
    (p : (b : B) → Ω b → ℝ) (q : (∀ b, Ω b) → ℝ)
    (hp : ∀ b t, 0 ≤ p b t) (hprob : ∀ b, ∑ t, p b t = 1)
    (hassoc : ∀ b, ∀ u v : Ω b → ℝ, Monotone u → Monotone v →
      (∑ t, p b t * u t) * (∑ t, p b t * v t) ≤ ∑ t, p b t * (u t * v t))
    (hindep : ∀ x, q x = ∏ b, p b (x b))
    (A : (∀ b, Ω b) → Finset ι) (hA : Monotone A)
    (reads : ι → Finset B)
    (hread : ∀ i (x y : ∀ b, Ω b), (∀ b ∈ reads i, x b = y b) → (i ∈ A x ↔ i ∈ A y))
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hbudget : ∀ b, ∑ i ∈ univ.filter (fun i => b ∈ reads i), w i ≤ 1)
    (bias : ι → ℝ) (hbias : ∀ i, bias i = (∑ x, q x * (if i ∈ A x then 1 else 0)) ^ w i)
    (f : Finset ι → ℝ) (hf : Monotone f) :
    (∑ x, q x * f (A x)) ≤
      ∑ t : Finset ι, (∏ i, if i ∈ t then bias i else 1 - bias i) * f t := by
  let X (x : ∀ b, Ω b) (i : ι) : ℝ := if i ∈ A x then 1 else 0
  have hX : Monotone X := by
    intro x y hxy i
    by_cases hi : i ∈ A x
    · simp [X, hi, show i ∈ A y from hA hxy hi]
    · simp only [X, ite_eq_right hi]
      split
      · exact zero_le_one
      · exact le_rfl
  have hmem (x) : X x ∈ Set.Icc 0 1 := by
    constructor <;> intro i <;> by_cases hi : i ∈ A x <;> simp [X, hi]
  have hr (i) (x y : ∀ b, Ω b) (h : ∀ b ∈ reads i, x b = y b) : X x i = X y i := by
    simp only [X, hread i x y h]
  have h := product_average hp hprob hassoc hf hw reads hbudget hX hmem hr
  have he (x) : bitExtension f w (X x) = f (A x) := bitExtension_vertex f hw (A x)
  simp only [he] at h
  simp only [hbias, hindep]
  simpa only [bitExtension, weightedBits, bitAverage, bitMass, powerset_univ, X] using h

/-- At most `k` readers per block permit the common exponent `1/k`. -/
theorem read_k_domination
    (p : (b : B) → Ω b → ℝ) (q : (∀ b, Ω b) → ℝ)
    (hp : ∀ b t, 0 ≤ p b t) (hprob : ∀ b, ∑ t, p b t = 1)
    (hassoc : ∀ b, ∀ u v : Ω b → ℝ, Monotone u → Monotone v →
      (∑ t, p b t * u t) * (∑ t, p b t * v t) ≤ ∑ t, p b t * (u t * v t))
    (hindep : ∀ x, q x = ∏ b, p b (x b))
    (A : (∀ b, Ω b) → Finset ι) (hA : Monotone A)
    (reads : ι → Finset B)
    (hread : ∀ i (x y : ∀ b, Ω b), (∀ b ∈ reads i, x b = y b) → (i ∈ A x ↔ i ∈ A y))
    (k : ℕ) (hk : 0 < k)
    (hcount : ∀ b, (univ.filter (fun i => b ∈ reads i)).card ≤ k)
    (bias : ι → ℝ)
    (hbias : ∀ i, bias i = (∑ x, q x * (if i ∈ A x then 1 else 0)) ^ (1 / (k : ℝ)))
    (f : Finset ι → ℝ) (hf : Monotone f) :
    (∑ x, q x * f (A x)) ≤
      ∑ t : Finset ι, (∏ i, if i ∈ t then bias i else 1 - bias i) * f t := by
  have hpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine weighted_domination p q hp hprob hassoc hindep A hA reads hread
    (fun _ => 1 / (k : ℝ)) (fun _ => one_div_pos.mpr hpos) ?_ bias hbias f hf
  intro b
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  exact (div_le_one hpos).mpr (Nat.cast_le.mpr (hcount b))

end ReadProduct

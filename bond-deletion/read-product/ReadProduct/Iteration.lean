import ReadProduct.Block
import ReadProduct.Resample

/-!
# Averaging over independent associated blocks

Induct on the blocks still allowed to affect the vector. All expectations
remain on the original product, including after a coordinate is integrated
out. `sum_resample` preserves each marginal and identifies the average of
the conditional test with its original expectation.
-/

namespace ReadProduct
open Finset Function

variable {B ι : Type} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]
  {Ω : B → Type} [∀ b, Fintype (Ω b)] [∀ b, Preorder (Ω b)]
  {p : (b : B) → Ω b → ℝ} {w : ι → ℝ} {f : Finset ι → ℝ}

/-- The product inequality for arbitrary increasing closed-cube coordinates.
The budget is local to each block, with no bound on the total across blocks. -/
theorem product_average (hp : ∀ b t, 0 ≤ p b t) (hprob : ∀ b, ∑ t, p b t = 1)
    (hassoc : ∀ b, ∀ u v : Ω b → ℝ, Monotone u → Monotone v →
      (∑ t, p b t * u t) * (∑ t, p b t * v t) ≤ ∑ t, p b t * (u t * v t))
    (hf : Monotone f) (hw : ∀ i, 0 < w i) (reads : ι → Finset B)
    (hbudget : ∀ b, ∑ i ∈ univ.filter (fun i => b ∈ reads i), w i ≤ 1)
    {X : (∀ b, Ω b) → ι → ℝ} (hX : Monotone X) (hmem : ∀ x, X x ∈ Set.Icc 0 1)
    (hread : ∀ i (x y : ∀ b, Ω b), (∀ b ∈ reads i, x b = y b) → X x i = X y i) :
    (∑ x : ∀ b, Ω b, (∏ b, p b (x b)) * bitExtension f w (X x)) ≤
      bitExtension f w (fun i => ∑ x : ∀ b, Ω b, (∏ b, p b (x b)) * X x i) := by
  let q (x : ∀ b, Ω b) := ∏ b, p b (x b)
  have htotal : ∑ x, q x = 1 := product_total hprob
  have hq (x) : 0 ≤ q x := prod_nonneg fun b _ => hp b (x b)
  have aux (s : Finset B) : ∀ Z : (∀ b, Ω b) → ι → ℝ,
      Monotone Z → (∀ x, Z x ∈ Set.Icc 0 1) →
      (∀ i (x y : ∀ b, Ω b), (∀ b ∈ s, b ∈ reads i → x b = y b) → Z x i = Z y i) →
      (∑ x, q x * bitExtension f w (Z x)) ≤ bitExtension f w (fun i => ∑ x, q x * Z x i) := by
    induction s using Finset.induction_on with
    | empty =>
      intro Z _ _ hr
      have hconst (x) : (fun i => ∑ y, q y * Z y i) = Z x := by
        funext i
        have h (y) : Z y i = Z x i := hr i y x (by simp)
        simp only [h, ← sum_mul, htotal, one_mul]
      calc
        _ = ∑ x, q x * bitExtension f w (fun i => ∑ y, q y * Z y i) := by
          refine sum_congr rfl fun x _ => ?_
          rw [hconst x]
        _ ≤ _ := by rw [← sum_mul, htotal, one_mul]
    | @insert b s hb ih =>
      intro Z hZ hz hr
      let Y (x : ∀ j, Ω j) (i : ι) := ∑ t, p b t * Z (update x b t) i
      have hY : Monotone Y := by
        intro x y hxy i
        refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hZ ?_ i) (hp b t)
        exact update_le_update_iff.mpr ⟨le_rfl, fun j _ => hxy j⟩
      have hy (x) : Y x ∈ Set.Icc 0 1 := by
        constructor
        · intro i
          exact sum_nonneg fun t _ => mul_nonneg (hp b t) ((hz (update x b t)).1 i)
        · intro i
          exact (sum_le_sum (s := univ) (fun t _ =>
            mul_le_of_le_one_right (hp b t) ((hz (update x b t)).2 i))).trans_eq (hprob b)
      have hr' (i) (x y : ∀ j, Ω j) (h : ∀ j ∈ s, j ∈ reads i → x j = y j) : Y x i = Y y i := by
        refine sum_congr rfl fun t _ => congrArg (p b t * ·) (hr i _ _ ?_)
        intro j hj hjr
        rcases mem_insert.mp hj with rfl | hj
        · simp
        · have hjb : j ≠ b := fun he => hb (he ▸ hj)
          rw [update_of_ne hjb, update_of_ne hjb, h j hj hjr]
      have hstep (x) : (∑ t, p b t * bitExtension f w (Z (update x b t))) ≤
          bitExtension f w (Y x) := by
        refine block_average (hp b) (hprob b) (hassoc b) hf hw (hbudget b)
          (X := fun t => Z (update x b t)) (hZ.comp update_mono)
          (fun t => hz _) (hz x) ?_
        intro t i hi
        apply hr
        intro j _ hj
        have hjb : j ≠ b := by
          rintro rfl
          exact hi (mem_filter.mpr ⟨mem_univ _, hj⟩)
        exact update_of_ne hjb _ _
      have hmean : (fun i => ∑ x, q x * Y x i) = (fun i => ∑ x, q x * Z x i) :=
        funext fun i => sum_resample b (hprob b) (fun x => Z x i)
      calc
        _ = ∑ x, q x * ∑ t, p b t * bitExtension f w (Z (update x b t)) :=
          (sum_resample b (hprob b) (fun x => bitExtension f w (Z x))).symm
        _ ≤ ∑ x, q x * bitExtension f w (Y x) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep x) (hq x)
        _ ≤ bitExtension f w (fun i => ∑ x, q x * Y x i) := ih Y hY hy hr'
        _ = _ := congrArg (bitExtension f w) hmean
  exact aux univ X hX hmem fun i x y h => hread i x y fun b => h b (mem_univ b)

end ReadProduct

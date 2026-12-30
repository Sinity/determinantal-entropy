import LongRunVariance.PathProduct

noncomputable section
namespace LongRunVariance.Symbol
open Finset
variable {n : ℕ}

def partialSums {R : Type} [AddCommMonoid R] (x : Fin n → R) (i : Fin n) :=
  ∑ j ∈ Iic i, x j

lemma prefix_injective : Function.Injective (partialSums (R := ℝ) (n := n)) := by
  intro x y h
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e := congrFun h i
    have eq : Iic i = insert i (Iio i) := by
      ext k; simp [le_iff_eq_or_lt]
    have g : ∑ j ∈ Iio i, x j = ∑ j ∈ Iio i, y j :=
      sum_congr rfl fun j hj => ih j (mem_Iio.mp hj)
    simp only [partialSums,eq,sum_insert (by simp : i ∉ Iio i),g] at e
    exact add_right_cancel e

def step (x : ℤ) := (x : ℝ) + 1/2

def height (v : Fin (n+1) → ℤ) (i : Fin (n+1)) := partialSums v i

def extendEdge (y : Fin n → ℤ) (i : Fin (n+1)) :=
  if h : i.val < n then y ⟨i.val,h⟩ else 0

def code (z : (Fin (n+1) → ℤ) × (Fin n → ℤ)) (i : Fin (n+1)) :=
  height z.1 i + extendEdge z.2 i

def decode (s : Fin (n+1) → ℤ) :=
  Function.invFun (partialSums (R := ℝ) (n := n+1))
    (fun i => (s i : ℝ) + ∑ _j ∈ Iic i, (1:ℝ)/2)

lemma prefix_basis (j : Fin (n+1)) (i : Fin (n+1)) :
    partialSums (basis (n+1) j.val) i = if j ≤ i then 1 else 0 := by
  simp [partialSums,basis,← Fin.ext_iff]

lemma prefix_path (z : (Fin (n+1) → ℤ) × (Fin n → ℤ)) (i : Fin (n+1)) :
    partialSums (pathValue step (fun k : ℤ => (k:ℝ)) z) i =
      (code z i : ℝ) + ∑ _j ∈ Iic i, (1:ℝ)/2 := by
  have E (j : Fin n) :
      partialSums (basis (n+1) j.val) i - partialSums (basis (n+1) (j.val+1)) i =
        if j.castSucc = i then 1 else 0 := by
    change partialSums (basis (n+1) j.castSucc.val) i - partialSums (basis (n+1) j.succ.val) i = _
    rw [prefix_basis j.castSucc,prefix_basis j.succ]
    simp only [Fin.le_def,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
    split_ifs <;> first | norm_num; done | omega
  have A : (∑ j : Fin (n+1), step (z.1 j) * partialSums (basis (n+1) j.val) i) =
      (height z.1 i : ℝ) + ∑ _j ∈ Iic i, (1:ℝ)/2 := by
    simp_rw [prefix_basis,mul_ite,mul_one,mul_zero]
    rw [← sum_filter,show univ.filter (fun j => j ≤ i) = Iic i by ext; simp]
    simp [step,height,partialSums,sum_add_distrib]
  have B : (∑ j : Fin n, (z.2 j : ℝ) * (partialSums (basis (n+1) j.val) i -
      partialSums (basis (n+1) (j.val+1)) i)) = (extendEdge z.2 i : ℝ) := by
    simp_rw [E]
    unfold extendEdge
    split
    next hi =>
      rw [sum_eq_single (⟨i.val,hi⟩ : Fin n)]
      · simp [Fin.ext_iff]
      · intro j _ hj
        have ne : j.castSucc ≠ i := by
          intro e
          apply hj
          apply Fin.ext
          simpa using congrArg Fin.val e
        rw [if_neg ne,mul_zero]
      · simp
    next hi =>
      rw [Int.cast_zero]
      apply sum_eq_zero
      intro j _
      have ne : j.castSucc ≠ i := by intro e; apply hi; rw [← e]; exact j.isLt
      rw [if_neg ne,mul_zero]
  unfold pathValue linearOutput partialSums
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,sum_add_distrib]
  rw [sum_comm,sum_comm (s := Iic i)]
  simp only [← mul_sum,sum_sub_distrib]
  unfold partialSums at A B
  rw [A,B,code,Int.cast_add]
  ring

lemma decode_code (z : (Fin (n+1) → ℤ) × (Fin n → ℤ)) :
    decode (code z) = pathValue step (fun k : ℤ => (k:ℝ)) z := by
  unfold decode
  rw [← funext (prefix_path z)]
  exact Function.leftInverse_invFun prefix_injective _

#print axioms decode_code
end LongRunVariance.Symbol

import LongRunVariance.Signed
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
namespace LongRunVariance.Symbol
open Finset

set_option maxHeartbeats 1600000 in
lemma tensor_sum {X : Type} {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (f : Fin n → X → 𝕜) (c : Fin n → 𝕜)
    (h : ∀ i, HasSum (f i) (c i)) :
    HasSum (fun x : Fin n → X => ∏ i, f i (x i)) (∏ i, c i) := by
  induction n with
  | zero =>
    simpa using (hasSum_fintype (fun x : Fin 0 → X => ∏ i, f i (x i)))
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
    apply e.hasSum_iff.mp
    have g := ih (fun i => f i.succ) (fun i => c i.succ) (fun i => h i.succ)
    have s := summable_mul_of_summable_norm
      (h 0).summable.norm g.summable.norm
    have a := (h 0).mul g s
    rw [Fin.prod_univ_succ c]
    convert a using 1
    funext x
    rw [Function.comp_apply,Fin.prod_univ_succ]
    simp [e]

variable {I X : Type} [Fintype I] {n : ℕ}

def inputMass (w : X → ℝ) (x : Fin n → X) := ∏ i, w (x i)

def linearOutput (v : X → ℝ) (u : Fin n → I → ℝ) (x : Fin n → X) :=
  ∑ i, v (x i) • u i

def transforms (w v : X → ℝ) (q : ℝ → ℂ) :=
  ∀ t : ℝ, HasSum (fun x => w x • Complex.exp (↑(v x * t) * Complex.I)) (q t)

theorem tensor_transform {w v : X → ℝ} {q : ℝ → ℂ} (h : transforms w v q)
    (u : Fin n → I → ℝ) (L : StrongDual ℝ (I → ℝ)) :
    HasSum (fun x : Fin n → X => inputMass w x •
      Complex.exp (L (linearOutput v u x) * Complex.I)) (∏ i, q (L (u i))) := by
  have g := tensor_sum (fun i x => w x • Complex.exp (↑(v x * L (u i)) * Complex.I))
    (fun i => q (L (u i))) (fun i => h _)
  convert g using 1
  funext x
  simp only [linearOutput,inputMass,map_sum,map_smul,smul_eq_mul,Complex.ofReal_sum,
    sum_mul,Complex.exp_sum,Complex.real_smul,Complex.ofReal_prod,prod_mul_distrib]

#print axioms tensor_transform
end LongRunVariance.Symbol

namespace LongRunVariance.Symbol
lemma complex_pair {I J : Type} {a b : ℂ} {f : I → ℂ} {g : J → ℂ}
    (h : HasSum f a) (k : HasSum g b) :
    HasSum (fun z : I × J => f z.1 * g z.2) (a * b) := by
  have s := summable_mul_of_summable_norm h.summable.norm k.summable.norm
  exact h.mul k s
end LongRunVariance.Symbol

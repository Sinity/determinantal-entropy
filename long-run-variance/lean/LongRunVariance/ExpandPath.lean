import LongRunVariance.Mix

noncomputable section
namespace LongRunVariance.Symbol
open Finset
variable {n : ℕ}

def component (η : ℝ) (A b : ℤ → ℝ) (flag : Bool) (x : ℤ) :=
  if flag then η*b x else (1-η)*A x

def expanded (η : ℝ) (A b p : ℤ → ℝ) (s : Fin (n+1) → ℤ)
    (J : Fin (n+1) → Bool) (v : compatible s) :=
  (∏ i, component η A b (J i) (v.val i)) *
    ∏ j : Fin n, p (forced s v.val j)

set_option maxHeartbeats 1800000 in
lemma tensor_real {m : ℕ} (f : Fin m → ℤ → ℝ) (h : ∀ i, Summable (f i)) :
    Summable (fun x : Fin m → ℤ => ∏ i, f i (x i)) := by
  exact (tensor_sum f (fun i => ∑' x, f i x) (fun i => (h i).hasSum)).summable

lemma paired_sum {X Y V : Type} {f : X → ℝ} {g : Y → ℝ} (a : Summable f)
    (b : Summable g) (e : V → X × Y) (inj : Function.Injective e) :
    Summable (fun v => f (e v).1 * g (e v).2) :=
  (cross_sum a.hasSum b.hasSum).summable.comp_injective inj

lemma expanded_sum (η : ℝ) {A b p : ℤ → ℝ} (ha : Summable A) (hb : Summable b)
    (hp : Summable p) (s : Fin (n+1) → ℤ) (J : Fin (n+1) → Bool) :
    Summable (expanded η A b p s J) := by
  have g (i) : Summable (component η A b (J i)) := by
    cases J i
    · exact ha.mul_left _
    · exact hb.mul_left _
  have x := tensor_real (fun i => component η A b (J i)) g
  have y := tensor_real (fun _ : Fin n => p) (fun _ => hp)
  let e (v : compatible s) := (v.val,forced s v.val)
  have h : Function.Injective e := fun _ _ he => Subtype.ext (congrArg Prod.fst he)
  exact paired_sum x y e h

/-- Boolean masks specify broad steps, including the empty mask. Absolute
summability justifies every interchange with the fixed-output fiber. -/
theorem expand_path (η : ℝ) {A b p : ℤ → ℝ} (ha : Summable A) (hb : Summable b)
    (hp : Summable p) (s : Fin (n+1) → ℤ) :
    pathMass (mix η A b) p s =
      ∑ J : Fin (n+1) → Bool, ∑' v : compatible s, expanded η A b p s J v := by
  rw [← Summable.tsum_finsetSum (fun J _ => expanded_sum η ha hb hp s J)]
  unfold pathMass
  apply tsum_congr
  intro v
  have e (i : Fin (n+1)) :
      mix η A b (v.val i) = ∑ j : Bool, component η A b j (v.val i) := by
    simp [component,mix,add_comm]
  simp_rw [e]
  rw [Fintype.prod_sum (fun i j => component η A b j (v.val i)),sum_mul]
  rfl

#print axioms expand_path
end LongRunVariance.Symbol

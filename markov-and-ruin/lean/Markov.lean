import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Probability.Independence.Integration
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Filter Finset LinearMap
open scoped Topology
noncomputable section
namespace Merged
variable {S : Type} [Fintype S] [Nonempty S]
abbrev V (S : Type) := S → ℝ
structure Chain (S : Type) where
  P : V S →ₗ[ℝ] V S
  mono : Monotone P
  const : ∀ a : ℝ, P (fun _ => a) = fun _ => a

variable (p : Chain S)

lemma drift (h g : V S) (hg : p.P g = g) (hh : h - p.P h = g) (i : S) : g i ≤ 0 := by
  obtain ⟨j, _, hj⟩ := exists_min_image univ h univ_nonempty
  have H (n : ℕ) : (fun _ => h j) ≤ h - (n : ℝ) • g := by
    induction n with
    | zero => simpa using (show (fun _ => h j) ≤ h from fun x => hj x (mem_univ _))
    | succ n ih =>
      have t := p.mono ih
      rw [p.const, map_sub, map_smul, hg, show p.P h = h - g by rw [← hh]; abel] at t
      push_cast
      rw [add_smul, one_smul, show h - ((n : ℝ) • g + g) = h - g - (n : ℝ) • g by abel]; exact t
  by_contra! hp
  obtain ⟨n, hn⟩ := exists_nat_gt ((h i - h j) / g i)
  have := (div_lt_iff₀ hp).mp hn
  have b := H n i
  simp at b
  linarith

theorem decompose (w : V S) : ∃ g h : V S, p.P g = g ∧ w = g + (h - p.P h) := by
  let L : V S →ₗ[ℝ] V S := LinearMap.id - p.P
  have H : LinearMap.range L ⊓ ker L = ⊥ := by
    apply eq_bot_iff.mpr
    rintro g ⟨⟨h, rfl⟩, hg⟩
    have e : p.P (L h) = L h := (sub_eq_zero.mp (show L h - p.P (L h) = 0 from mem_ker.mp hg)).symm
    change L h = 0
    ext i
    have a := drift p h (L h) e rfl i
    have b := drift p (-h) (-(L h)) (by rw [map_neg, e]) (by rw [map_neg]; change -h - -p.P h = -(h - p.P h); abel) i
    simp only [Pi.neg_apply] at b
    exact le_antisymm a (neg_nonpos.mp b)
  have ht : LinearMap.range L ⊔ ker L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have d := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range L) (ker L)
    rw [H, finrank_range_add_finrank_ker] at d
    simpa using d
  obtain ⟨x, ⟨h, rfl⟩, g, hg, hw⟩ := Submodule.mem_sup.mp (show w ∈ LinearMap.range L ⊔ ker L by rw [ht]; trivial)
  exact ⟨g, h, (sub_eq_zero.mp (show g - p.P g = 0 from mem_ker.mp hg)).symm, hw.symm.trans (add_comm _ _)⟩

def total (w : V S) : ℕ → V S
  | 0 => 0
  | n+1 => w + p.P (total w n)

def avg (w : V S) (i : S) (n : ℕ) := total p w n i / (n:ℝ)

def collapse (R : Finset S) (r : S) (x : S) : S := by
  classical
  exact if x ∈ R then r else x

def merge (q : S → S) : Chain S where
  P := { toFun := fun f x => p.P f (q x)
         map_add' := by intros; simp; rfl
         map_smul' := by intros; simp; rfl }
  mono := fun _ _ h x => p.mono h (q x)
  const := by intro a; simp [p.const]

lemma upper (w g h : V S) (hg : p.P g ≤ g) (hh : w + p.P h ≤ h + g)
    (i : S) : ∃ C : ℝ, ∀ n : ℕ, total p w n i ≤ n * g i + C := by
  obtain ⟨j, _, hj⟩ := exists_min_image univ h univ_nonempty
  have H (n : ℕ) : total p w n ≤ (n:ℝ) • g + h - (fun _ => h j) := by
    induction n with
    | zero =>
      intro x
      simp [total, sub_nonneg, hj x (mem_univ x)]
    | succ n ih =>
      have t := p.mono ih
      rw [map_sub, map_add, map_smul, p.const] at t
      intro x
      have u := t x
      have v := hh x
      have z := mul_le_mul_of_nonneg_left (hg x) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      simp [total] at u v ⊢
      linarith
  refine ⟨h i - h j, fun n => ?_⟩
  have := H n i
  simp at this
  linarith

lemma total_neg (w : V S) (n : ℕ) : total p (-w) n = -total p w n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, total, ih, map_neg]; abel

lemma bound (w g h : V S) (hg : p.P g ≤ g) (hh : w + p.P h ≤ h + g)
    (i : S) : ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 (g i)) ∧ ∀ᶠ n in atTop, avg p w i n ≤ f n := by
  obtain ⟨C, hC⟩ := upper p w g h hg hh i
  refine ⟨fun n => g i + C / n, ?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := g i)).add
      ((tendsto_const_nhds (x := C)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    unfold avg
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne', mul_comm]
    exact hC n

lemma convergence (w g h : V S) (hg : p.P g = g) (hw : w = g + (h - p.P h))
    (i : S) : Tendsto (avg p w i) atTop (𝓝 (g i)) := by
  obtain ⟨f,hf,uf⟩ := bound p w g h hg.le (by rw [hw]; exact le_of_eq (by abel)) i
  obtain ⟨b,hb,ub⟩ := bound p (-w) (-g) (-h) (by rw [map_neg, hg])
    (by rw [hw, map_neg]; exact le_of_eq (by abel)) i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => -b n) (by simpa using hb.neg) hf ?_ uf
  filter_upwards [ub] with n hn
  simpa [avg, total_neg, neg_div, neg_le] using hn

def cost (w : V S) (i : S) := limUnder atTop (avg p w i)

theorem cost_limit (w : V S) (i : S) : Tendsto (avg p w i) atTop (𝓝 (cost p w i)) := by
  obtain ⟨g,h,hg,hw⟩ := decompose p w
  have t := convergence p w g h hg hw i
  unfold cost
  rw [t.limUnder_eq]
  exact t

lemma choose_rep (R : Finset S) (hr : R.Nonempty) (g h : V S) :
    ∃ r ∈ R, ∃ K : ℝ, ∀ x, g (collapse R r x) ≤ g x ∧
      (h + K • g) (collapse R r x) ≤ (h + K • g) x := by
  classical
  obtain ⟨a, ha, ga⟩ := exists_min_image R g hr
  obtain ⟨r, hr', hrmin⟩ := exists_min_image (R.filter fun x => g x = g a) h
    ⟨a, mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨hrR, gr⟩ := mem_filter.mp hr'
  let ratio := fun x => (h r - h x) / (g x - g r)
  obtain ⟨b, _, hb⟩ := exists_max_image R ratio hr
  refine ⟨r, hrR, ratio b, fun x => ?_⟩
  by_cases hx : x ∈ R
  · have lower : g r ≤ g x := gr.trans_le (ga x hx)
    simp only [collapse, if_pos hx, lower, true_and, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lower.eq_or_lt with he|hl
    · have hh := hrmin x (mem_filter.mpr ⟨hx, he.symm.trans gr⟩)
      rw [he]; linarith
    · have H := (div_le_iff₀ (sub_pos.mpr hl)).mp (show (h r - h x) / (g x - g r) ≤ ratio b from hb x hx)
      linarith
  · simp [collapse,hx]

def mergedCost (w : V S) (R : Finset S) (i r : S) :=
  cost (merge p (collapse R r)) (w ∘ collapse R r) i

theorem lower (w : V S) (R : Finset S) (hr : R.Nonempty) (i : S) :
    ∃ r ∈ R, mergedCost p w R i r ≤ cost p w i := by
  obtain ⟨g,h,hg,hw⟩ := decompose p w
  obtain ⟨r,hrR,K,hK⟩ := choose_rep R hr g h
  let q := collapse R r
  let b := h + K • g
  have eq : w + p.P b = b + g := by
    unfold b
    rw [hw, map_add, map_smul, hg]
    abel
  have mg : (merge p q).P g ≤ g := by
    intro x
    change p.P g (q x) ≤ g x
    rw [hg]
    exact (hK x).1
  have mb : w ∘ q + (merge p q).P b ≤ b + g := by
    intro x
    change (w + p.P b) (q x) ≤ b x + g x
    rw [eq]
    exact add_le_add (hK x).2 (hK x).1
  obtain ⟨f,hf,uf⟩ := bound (merge p q) (w ∘ q) g b mg mb i
  refine ⟨r, hrR, ?_⟩
  have e : cost p w i = g i := (convergence p w g h hg hw i).limUnder_eq
  rw [e]
  exact le_of_tendsto_of_tendsto (cost_limit (merge p q) (w ∘ q) i) hf uf

lemma cost_neg (w : V S) (i : S) : cost p (-w) i = -cost p w i := by
  apply tendsto_nhds_unique (cost_limit p (-w) i)
  have e : avg p (-w) i = fun n => -avg p w i n := by
    funext n
    rw [avg, avg, total_neg, Pi.neg_apply, neg_div]
  rw [e]
  exact (cost_limit p w i).neg

theorem enclosure (w : V S) (R : Finset S) (hr : R.Nonempty) (i : S) :
    (∃ r ∈ R, mergedCost p w R i r ≤ cost p w i) ∧
    (∃ r ∈ R, cost p w i ≤ mergedCost p w R i r) := by
  refine ⟨lower p w R hr i, ?_⟩
  obtain ⟨r,hrR,h⟩ := lower p (-w) R hr i
  refine ⟨r,hrR,?_⟩
  unfold mergedCost at *
  rw [show (-w) ∘ collapse R r = -(w ∘ collapse R r) from rfl, cost_neg, cost_neg, neg_le_neg_iff] at h
  exact h


/-- The transition operator of an arbitrary finite row-stochastic matrix. -/
def stochastic (A : S → S → ℝ) (pos : ∀ i j, 0 ≤ A i j) (one : ∀ i, ∑ j, A i j = 1) : Chain S where
  P := { toFun := fun f i => ∑ j, A i j * f j
         map_add' := by intro f g; ext i; simp [mul_add, Finset.sum_add_distrib]
         map_smul' := by
           intro c f
           ext i
           simp [Finset.mul_sum, mul_left_comm] }
  mono := by
    intro f g h i
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (pos i j)
  const := by
    intro a
    ext i
    change ∑ j, A i j * a = a
    rw [← Finset.sum_mul, one, one_mul]

/-- Every step pays at the representative and draws from its original row.
All transitions into R therefore contribute to the same continuation value. -/
lemma merged_step (A : S → S → ℝ) (pos : ∀ i j, 0 ≤ A i j) (one : ∀ i, ∑ j, A i j = 1)
    (w : V S) (R : Finset S) (r : S) (x : S) (n : ℕ) :
    let q := collapse R r
    let T := total (merge (stochastic A pos one) q) (w ∘ q)
    T (n+1) x = w (q x) + ∑ y, A (q x) y * T n (q y) := by
  intro q T
  have E (m : ℕ) (y : S) : T m (q y) = T m y := by
    have e : q (q y) = q y := by
      classical
      by_cases hy : y ∈ R <;> simp [q, collapse, hy]
    cases m with
    | zero => rfl
    | succ m =>
      change w (q (q y)) + ∑ z, A (q (q y)) z * T m z = w (q y) + ∑ z, A (q y) z * T m z
      rw [e]
  simp_rw [E n]
  rfl

theorem main (A : S → S → ℝ) (pos : ∀ i j, 0 ≤ A i j) (one : ∀ i, ∑ j, A i j = 1)
    (w : V S) (R : Finset S) (hr : R.Nonempty) (i : S) :
    let P := stochastic A pos one
    (∃ r ∈ R, mergedCost P w R i r ≤ cost P w i) ∧
    (∃ r ∈ R, cost P w i ≤ mergedCost P w R i r) :=
  enclosure _ w R hr i

#print axioms Merged.main
#print axioms Merged.cost_limit
#print axioms Merged.merged_step
end Merged
open Set Filter
open scoped Topology
noncomputable section
namespace Quadratic

def mix (a b x y : ℝ) := (a*x + b*y)/(x+y)

lemma bounds {a b x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    mix a b x y ∈ Icc (min a b) (max a b) := by
  unfold mix
  constructor
  · rw [le_div_iff₀ (by positivity : 0 < x+y), mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hx.le)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hy.le)
  · rw [div_le_iff₀ (by positivity : 0 < x+y), mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hy.le)

lemma positive {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    0 < mix a b x y := by unfold mix; positivity

/-- Positive solution to A z² + B z = C, even if B is negative. -/
def root (A B C : ℝ) := (Real.sqrt (B^2 + 4*A*C) - B)/(2*A)

lemma root_spec {A B C : ℝ} (ha : 0 < A) (hc : 0 < C) :
    0 < root A B C ∧ A * root A B C ^ 2 + B * root A B C = C := by
  have hh := Real.sq_sqrt (by positivity : 0 ≤ B^2 + 4*A*C)
  have hn := Real.sqrt_nonneg (B^2 + 4*A*C)
  unfold root
  constructor
  · apply div_pos _ (by positivity)
    nlinarith [mul_pos ha hc]
  · field_simp
    rw [mul_comm 4 A] at hh
    nlinarith

/-- Given x, eliminate y from y = mix c d x z, z = mix e f x y. -/
def third (c d e f x : ℝ) :=
  root (x+d) (x^2 + c*x - e*x - f*d) (e*x^2 + f*c*x)

lemma third_spec {c d e f x : ℝ} (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hf : 0 < f) (hx : 0 < x) :
    0 < third c d e f x ∧ third c d e f x = mix e f x (mix c d x (third c d e f x)) := by
  have h := root_spec (B := x^2 + c*x - e*x - f*d) (by positivity : 0 < x+d)
    (by positivity : 0 < e*x^2 + f*c*x)
  change 0 < third c d e f x ∧ (x+d) * third c d e f x ^ 2 + (x^2 + c*x - e*x - f*d) * third c d e f x = e*x^2 + f*c*x at h
  refine ⟨h.1, ?_⟩
  have hz := h.1
  have hy := positive hc hd hx hz
  rw [mix, eq_div_iff (by positivity)]
  unfold mix
  field_simp
  nlinarith [h.2]

lemma contMix {I : Set ℝ} {Y Z : ℝ → ℝ} (a b : ℝ)
    (cy : ContinuousOn Y I) (cz : ContinuousOn Z I)
    (yp : ∀ x ∈ I, 0 < Y x) (zp : ∀ x ∈ I, 0 < Z x) :
    ContinuousOn (fun x => mix a b (Y x) (Z x)) I :=
  ((continuousOn_const.mul cy).add (continuousOn_const.mul cz)).div
    (cy.add cz) (fun x hx => (add_pos (yp x hx) (zp x hx)).ne')

set_option maxHeartbeats 800000 in
theorem existence {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x = mix a b y z ∧
      y = mix c d x z ∧ z = mix e f x y := by
  let I := Icc (min a b) (max a b)
  let Z := third c d e f
  let Y := fun x => mix c d x (Z x)
  let F := fun x => mix a b (Y x) (Z x)
  have xp : ∀ x ∈ I, 0 < x := fun _ h => lt_of_lt_of_le (lt_min ha hb) h.1
  have zp : ∀ x ∈ I, 0 < Z x := fun x h => (third_spec hc hd he hf (xp x h)).1
  have yp : ∀ x ∈ I, 0 < Y x := fun x h => positive hc hd (xp x h) (zp x h)
  have cz : ContinuousOn Z I := by
    have ca : Continuous (fun x : ℝ => x+d) := by fun_prop
    have cb : Continuous (fun x : ℝ => x^2+c*x-e*x-f*d) := by fun_prop
    have cc : Continuous (fun x : ℝ => e*x^2+f*c*x) := by fun_prop
    exact ((((cb.pow 2).add ((continuous_const.mul ca).mul cc)).sqrt.sub cb).continuousOn).div
      (continuous_const.mul ca).continuousOn (fun x hx => (mul_pos (by norm_num : (0:ℝ) < 2) (add_pos (xp x hx) hd)).ne')
  have cy : ContinuousOn Y I := contMix c d continuousOn_id cz xp zp
  have cf : ContinuousOn F I := contMix a b cy cz yp zp
  have hm : ∀ x ∈ I, F x ∈ I := fun x h => bounds (yp x h) (zp x h)
  have ab : min a b ≤ max a b := min_le_max
  obtain ⟨x,hx,heq⟩ := intermediate_value_Icc ab (continuousOn_id.sub cf)
    (show (0:ℝ) ∈ Icc (min a b - F (min a b)) (max a b - F (max a b)) from
      ⟨sub_nonpos.mpr (hm _ (left_mem_Icc.mpr ab)).1, sub_nonneg.mpr (hm _ (right_mem_Icc.mpr ab)).2⟩)
  exact ⟨x,Y x,Z x,xp x hx,yp x hx,zp x hx, sub_eq_zero.mp heq,rfl,(third_spec hc hd he hf (xp x hx)).2⟩

/-- The ratio of two outputs is squeezed between the two input ratios
divided by each other. Both bounds are strict unless the inputs scale alike. -/
def Squeeze (x y z : ℝ) : Prop :=
  (y = z ∧ x = 1) ∨ (x * min y z < max y z ∧ min y z < x * max y z)

lemma swap {x y z : ℝ} (h : Squeeze x y z) : Squeeze x z y := by
  simpa only [Squeeze, min_comm z y, max_comm z y, eq_comm (a := z)] using h

lemma ratio_bound {a b y z u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy : 0 < y) (hz : 0 < z) (hu : 0 < u) (hv : 0 < v) :
    Squeeze (mix a b (u*y) (v*z) / mix a b y z) u v := by
  let m := min u v
  let M := max u v
  have hm : 0 < m := lt_min hu hv
  have hM : 0 < M := lt_max_of_lt_left hu
  let A := a*y + b*z
  let B := a*(u*y) + b*(v*z)
  let C := y+z
  let D := u*y + v*z
  have hA : 0 < A := by unfold A; positivity
  have hC : 0 < C := by unfold C; positivity
  have hD : 0 < D := by unfold D; positivity
  change Squeeze ((B / D) / (A / C)) u v
  rw [show (B / D) / (A / C) = B * C / (D * A) by field_simp]
  by_cases e : u = v
  · left
    refine ⟨e, (div_eq_one_iff_eq (by positivity)).mpr ?_⟩
    unfold B C D A
    rw [e]; ring
  right
  have lo : m * A ≤ B := by
    unfold A B
    rw [mul_add, mul_left_comm m a, mul_left_comm m b]
    exact add_le_add (by gcongr; exact min_le_left _ _) (by gcongr; exact min_le_right _ _)
  have hi : B ≤ M * A := by
    unfold A B
    rw [mul_add, mul_left_comm M a, mul_left_comm M b]
    exact add_le_add (by gcongr; exact le_max_left _ _) (by gcongr; exact le_max_right _ _)
  have mid : m * C < D ∧ D < M * C := by
    unfold m C D M
    rcases lt_or_gt_of_ne e with lt|lt
    · rw [min_eq_left lt.le, max_eq_right lt.le]
      constructor <;> nlinarith [mul_pos (sub_pos.mpr lt) hy, mul_pos (sub_pos.mpr lt) hz]
    · rw [min_eq_right lt.le, max_eq_left lt.le]
      constructor <;> nlinarith [mul_pos (sub_pos.mpr lt) hy, mul_pos (sub_pos.mpr lt) hz]
  change B * C / (D * A) * m < M ∧ m < B * C / (D * A) * M
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  constructor
  · calc
      _ ≤ M * A * C * m := by gcongr
      _ = M * (m * C * A) := by ring
      _ < _ := by gcongr; exact mid.1
  · calc
      _ < m * (M * C * A) := by gcongr; exact mid.2
      _ = m * A * C * M := by ring
      _ ≤ _ := by gcongr

lemma sorted {x y z : ℝ} (xy : x ≤ y) (yz : y ≤ z)
    (hx : Squeeze x y z) (hz : Squeeze z x y) : x = 1 ∧ y = 1 ∧ z = 1 := by
  simp only [Squeeze, min_eq_left yz, max_eq_right yz, min_eq_left xy, max_eq_right xy] at hx hz
  rcases hx with ⟨rfl,rfl⟩|⟨_,h⟩ <;> rcases hz with ⟨a,b⟩|⟨c,_⟩ <;> (try constructor) <;> (try constructor) <;> nlinarith

lemma squeezed {x y z : ℝ} (hx : Squeeze x y z) (hy : Squeeze y x z) (hz : Squeeze z x y) :
    x = 1 ∧ y = 1 ∧ z = 1 := by
  rcases le_total x y with xy|yx
  · rcases le_total y z with yz|zy
    · exact sorted xy yz hx hz
    rcases le_total x z with xz|zx
    · obtain ⟨a,b,c⟩ := sorted xz zy (swap hx) hy
      exact ⟨a,c,b⟩
    · obtain ⟨a,b,c⟩ := sorted zx xy hz (swap hy)
      exact ⟨b,c,a⟩
  · rcases le_total x z with xz|zx
    · obtain ⟨a,b,c⟩ := sorted yx xz hy (swap hz)
      exact ⟨b,a,c⟩
    rcases le_total y z with yz|zy
    · obtain ⟨a,b,c⟩ := sorted yz zx (swap hy) hx
      exact ⟨c,a,b⟩
    · obtain ⟨a,b,c⟩ := sorted zy yx (swap hz) (swap hx)
      exact ⟨c,b,a⟩

lemma relative {a b y z u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy : 0 < y) (hz : 0 < z) (hu : 0 < u) (hv : 0 < v) :
    Squeeze (mix a b u v / mix a b y z) (u/y) (v/z) := by
  simpa only [div_mul_cancel₀ _ hy.ne', div_mul_cancel₀ _ hz.ne'] using
    ratio_bound ha hb hy hz (div_pos hu hy) (div_pos hv hz)

theorem uniqueness {a b c d e f x y z u v w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (x1 : x = mix a b y z) (y1 : y = mix c d x z) (z1 : z = mix e f x y)
    (x2 : u = mix a b v w) (y2 : v = mix c d u w) (z2 : w = mix e f u v) :
    u = x ∧ v = y ∧ w = z := by
  have t := relative ha hb hy hz hv hw
  have s := relative hc hd hx hz hu hw
  have r := relative he hf hx hy hu hv
  rw [← x1, ← x2] at t
  rw [← y1, ← y2] at s
  rw [← z1, ← z2] at r
  obtain ⟨i,j,k⟩ := squeezed t s r
  exact ⟨(div_eq_one_iff_eq hx.ne').mp i,(div_eq_one_iff_eq hy.ne').mp j,(div_eq_one_iff_eq hz.ne').mp k⟩

#print axioms existence
#print axioms uniqueness

def Sol (a b c d e f : ℝ) (p : ℝ × ℝ × ℝ) :=
  let (x,y,z) := p
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
  x*(y+z) = a*y+b*z ∧ y*(x+z) = c*x+d*z ∧ z*(x+y) = e*x+f*y

theorem unique_nonzero {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    ∃! p, Sol a b c d e f p := by
  obtain ⟨x,y,z,hx,hy,hz,h1,h2,h3⟩ := existence ha hb hc hd he hf
  refine ⟨(x,y,z), ⟨hx.le,hy.le,hz.le,Or.inl hx.ne',?_,?_,?_⟩,?_⟩
  · exact (eq_div_iff (add_pos hy hz).ne').mp h1
  · exact (eq_div_iff (add_pos hx hz).ne').mp h2
  · exact (eq_div_iff (add_pos hx hy).ne').mp h3
  rintro ⟨u,v,w⟩ ⟨hu,hv,hw,hn,hu1,hv1,hw1⟩
  have up : 0 < u := by
    rcases hu.eq_or_lt with h|h
    · rw [← h, zero_mul] at hu1
      rcases hn with t|t|t
      · exact (t h.symm).elim
      · linarith [mul_pos ha (lt_of_le_of_ne hv (Ne.symm t)), mul_nonneg hb.le hw]
      · linarith [mul_pos hb (lt_of_le_of_ne hw (Ne.symm t)), mul_nonneg ha.le hv]
    · exact h
  have vp : 0 < v := by
    rcases hv.eq_or_lt with h|h
    · rw [← h,zero_mul] at hv1
      linarith [mul_pos hc up, mul_nonneg hd.le hw]
    · exact h
  have wp : 0 < w := by
    rcases hw.eq_or_lt with h|h
    · rw [← h,zero_mul] at hw1
      linarith [mul_pos he up, mul_pos hf vp]
    · exact h
  obtain ⟨rfl,rfl,rfl⟩ := uniqueness ha hb hc hd he hf hx hy hz up vp wp h1 h2 h3
    ((eq_div_iff (add_pos vp wp).ne').mpr hu1)
    ((eq_div_iff (add_pos up wp).ne').mpr hv1)
    ((eq_div_iff (add_pos up vp).ne').mpr hw1)
  rfl

#print axioms unique_nonzero
end Quadratic
namespace Quadratic

lemma cyclic {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    z/(y+z) * (x/(x+z)) + z/(y+z) * (y/(x+y)) + x/(x+z) * (y/(x+y)) < 1 := by
  field_simp
  have a := mul_pos (sq_pos_of_pos hx) hy
  have b := mul_pos (sq_pos_of_pos hy) hz
  have c := mul_pos (sq_pos_of_pos hz) hx
  rcases le_total x y with hxy|hyx
  · nlinarith [mul_le_mul_of_nonneg_right hxy (mul_pos hy hz).le]
  rcases le_total y z with hyz|hzy
  · nlinarith [mul_le_mul_of_nonneg_right hyz (mul_pos hx hz).le]
  · nlinarith [mul_le_mul_of_nonneg_right (hzy.trans hyx) (mul_pos hx hy).le]

lemma alt_bound {x y z p q r : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (p1 : p ≤ z/(y+z)) (q1 : q ≤ x/(x+z)) (r1 : r ≤ y/(x+y)) :
    p*q + p*r + q*r < 1 := by
  apply lt_of_le_of_lt _ (cyclic hx hy hz)
  gcongr

lemma sum_lt {p q r : ℝ} (hp : -1 < p ∧ p < 1) (hq : -1 < q ∧ q < 1)
    (hr : -1 < r ∧ r < 1) : p*q - p*r + q*r < 1 := by
  rcases le_total p q with pq|qp
  · nlinarith [mul_pos (sub_pos.mpr hq.2) (show 0 < 1+p by linarith),
      mul_nonneg (sub_nonneg.mpr pq) (sub_nonneg.mpr hr.2.le)]
  · nlinarith [mul_pos (sub_pos.mpr hp.2) (show 0 < 1+q by linarith),
      mul_nonneg (sub_nonneg.mpr qp) (show 0 ≤ 1+r by linarith)]

lemma mixed {a b c : ℝ} (ha : -1 < a) (hb : b < 1) (hc : -1 < c ∧ c < 1)
    (an : a ≤ 0) (bp : 0 ≤ b) : a*b + a*c + b*c < 1 := by
  rcases le_total 0 c with cp|cn
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg an bp, mul_nonpos_of_nonpos_of_nonneg an cp,
      mul_nonneg (sub_nonneg.mpr hb.le) cp]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg an bp, mul_nonpos_of_nonneg_of_nonpos bp cn,
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+a by linarith) cn]

theorem slope_bound {x y z p q r : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : -(y/(y+z)) < p ∧ p < z/(y+z))
    (hq : -(x/(x+z)) < q ∧ q < z/(x+z))
    (hr : -(x/(x+y)) < r ∧ r < y/(x+y)) :
    |p*q - p*r + q*r| < 1 := by
  have box {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
      (ht : -(a/(a+b)) < t ∧ t < b/(a+b)) : -1 < t ∧ t < 1 := by
    have e : a/(a+b) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have f : b/(a+b) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    constructor <;> linarith
  have P := box hy hz hp
  have Q := box hx hz hq
  have R := box hx hy hr
  have N : -1 < -q ∧ -q < 1 := by constructor <;> linarith
  refine abs_lt.mpr ⟨?_, sum_lt P Q R⟩
  rcases le_total 0 p with a|a <;> rcases le_total 0 (-q) with b|b
  · rcases le_total 0 r with c|c
    · nlinarith [alt_bound hx hy hz a b c hp.2.le (by linarith) hr.2.le]
    · nlinarith [mixed R.1 P.2 N c a]
  · nlinarith [mixed N.1 P.2 R b a]
  · nlinarith [mixed P.1 N.2 R a b]
  · rcases le_total 0 r with c|c
    · nlinarith [mixed P.1 R.2 N a c]
    · nlinarith [alt_bound hy hx hz (show 0 ≤ q by linarith) (neg_nonneg.mpr a)
        (neg_nonneg.mpr c) hq.2.le (by linarith) (by rw [add_comm y x]; linarith)]

#print axioms slope_bound
end Quadratic
open Filter Function
open scoped Topology
noncomputable section
namespace Quadratic
abbrev Plane := ℝ × ℝ

/-- Two consecutive starting values in the ball suffice, by induction in steps of two. -/
theorem local_double (F : Plane → Plane) (cont : ContinuousAt F 0) (fix : F 0 = 0)
    (k : ℝ) (k0 : 0 ≤ k) (k1 : k < 1)
    (h : ∀ᶠ u in 𝓝 (0 : Plane), ‖F (F u)‖ ≤ k * ‖u‖) :
    ∀ᶠ u in 𝓝 (0 : Plane), Tendsto (fun n : ℕ => F^[n] u) atTop (𝓝 0) := by
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp h
  have t : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [fix] using cont.tendsto
  have near : ∀ᶠ u : Plane in 𝓝 0, ‖u‖ < δ := by
    exact Metric.eventually_nhds_iff.mpr ⟨δ,hd, fun {y} h => by simpa using h⟩
  filter_upwards [near, t.eventually near] with u hu hv
  have B (n : ℕ) : ‖F^[n] u‖ < δ ∧ ‖F^[n] u‖ ≤ k^(n/2) * δ := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simpa using And.intro hu hu.le
      | 1 => simpa using And.intro hv hv.le
      | n+2 =>
        obtain ⟨hn,hb⟩ := ih n (by omega)
        have step := hδ (y := F^[n] u) (by simpa using hn)
        rw [show (n+2)/2 = n/2 + 1 by omega, pow_succ', mul_assoc]
        rw [iterate_succ_apply', iterate_succ_apply']
        exact ⟨step.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) k1.le).trans_lt hn),
          step.trans (mul_le_mul_of_nonneg_left hb k0)⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have divt : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    omega
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one k0 k1).comp divt).mul_const δ
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => (B n).2) (by simpa [Function.comp_def] using lim)

lemma row_bound (a b : ℝ) (u : Plane) :
    |a * u.1 + b * u.2| ≤ (|a| + |b|) * ‖u‖ := by
  rw [add_mul, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))

def planar (a b c : Plane → ℝ) (u : Plane) : Plane :=
  (a u * u.1 + b u * u.2, c u * u.1 - a u * u.2)

/-- A variable trace-zero matrix with strictly contractive square at the origin. -/
theorem planar_converges {a b c : Plane → ℝ}
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0) (hc : ContinuousAt c 0)
    (hs : |a 0 * a 0 + b 0 * c 0| < 1) :
    ∀ᶠ u in 𝓝 (0 : Plane), Tendsto (fun n : ℕ => (planar a b c)^[n] u) atTop (𝓝 0) := by
  let F := planar a b c
  have ct : ContinuousAt F 0 := by unfold F planar; fun_prop
  have fix : F 0 = 0 := by simp [F, planar]
  have ca : ContinuousAt (fun u => a (F u)) 0 := (show ContinuousAt a (F 0) by rw [fix]; exact ha).comp ct
  have cb : ContinuousAt (fun u => b (F u)) 0 := (show ContinuousAt b (F 0) by rw [fix]; exact hb).comp ct
  have cc : ContinuousAt (fun u => c (F u)) 0 := (show ContinuousAt c (F 0) by rw [fix]; exact hc).comp ct
  let A := fun u => a (F u)*a u+b (F u)*c u
  let B := fun u => a (F u)*b u-b (F u)*a u
  let C := fun u => c (F u)*a u-a (F u)*c u
  let D := fun u => c (F u)*b u+a (F u)*a u
  obtain ⟨k, hk, hk1⟩ := exists_between hs
  have h1 : ContinuousAt (fun u => |A u| + |B u|) 0 :=
    ((ca.mul ha).add (cb.mul hc)).abs.add ((ca.mul hb).sub (cb.mul ha)).abs
  have h2 : ContinuousAt (fun u => |C u| + |D u|) 0 :=
    ((cc.mul ha).sub (ca.mul hc)).abs.add ((cc.mul hb).add (ca.mul ha)).abs
  have l1 : |A 0| + |B 0| < k := by simpa [A,B,fix,mul_comm] using hk
  have l2 : |C 0| + |D 0| < k := by simpa [C,D,fix,mul_comm,add_comm] using hk
  apply local_double F ct fix k ((abs_nonneg _).trans hk.le) hk1
  filter_upwards [h1.eventually (gt_mem_nhds l1), h2.eventually (gt_mem_nhds l2)] with u h₁ h₂
  have e : F (F u) = (A u * u.1 + B u * u.2, C u * u.1 + D u * u.2) := by
    unfold A B C D F planar
    ext <;> dsimp <;> ring
  rw [e, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le ((row_bound _ _ u).trans (mul_le_mul_of_nonneg_right (le_of_lt h₁) (norm_nonneg _)))
    ((row_bound _ _ u).trans (mul_le_mul_of_nonneg_right (le_of_lt h₂) (norm_nonneg _)))

end Quadratic
open Filter Function
open scoped Topology
noncomputable section
namespace Quadratic
abbrev Triple := ℝ × ℝ × ℝ

def step (a b c d e f : ℝ) (t : Triple) : Triple :=
  (mix a b t.2.1 t.2.2, mix c d t.1 t.2.2, mix e f t.1 t.2.1)

def coord (x y z : ℝ) (t : Triple) : Plane :=
  ((t.1 / x) / (t.2.2 / z) - 1, (t.2.1 / y) / (t.2.2 / z) - 1)

def liftP (x y z : ℝ) (u : Plane) : Triple := (x*(1+u.1), y*(1+u.2), z)

def pos3 (t : Triple) := 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2

lemma rescale {a b k : ℝ} (hk : k ≠ 0) (x y : ℝ) :
    mix a b (x*k) (y*k) = mix a b x y := by
  unfold mix
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul, mul_div_mul_right _ _ hk]

lemma restore {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (a b c d e f : ℝ) {t : Triple} (ht : pos3 t) :
    step a b c d e f (liftP x y z (coord x y z t)) = step a b c d e f t := by
  let k := z/t.2.2
  have hk : k ≠ 0 := (div_pos hz ht.2.2).ne'
  have eq : liftP x y z (coord x y z t) = (t.1*k,t.2.1*k,t.2.2*k) := by
    have hu := ht.2.2
    unfold liftP coord k
    ext <;> dsimp <;> field_simp <;> ring
  rw [eq]
  simp only [step,rescale hk]

def slope (a x y z u v : ℝ) := y * (a-x) / (x*(y*(1+u)+z*(1+v)))

lemma slope_identity {a b x y z u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (fix : x = mix a b y z) (hu : 0 < 1+u) (hv : 0 < 1+v) :
    mix a b (y*(1+u)) (z*(1+v)) / x = 1 + slope a x y z u v * (u-v) := by
  have eq := (eq_div_iff (add_pos hy hz).ne').mp fix
  unfold mix slope
  have H := add_pos (mul_pos hy hu) (mul_pos hz hv)
  field_simp
  nlinarith [congrArg (fun t : ℝ => t*v) eq]

lemma slope_interval {a b x y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (fix : x = mix a b y z) :
    -(y/(y+z)) < slope a x y z 0 0 ∧ slope a x y z 0 0 < z/(y+z) := by
  have eq := (eq_div_iff (add_pos hy hz).ne').mp fix
  unfold slope
  simp only [add_zero, mul_one]
  constructor <;> field_simp <;> nlinarith [mul_pos ha hy, mul_pos hb hz]

lemma normalize {A B C p q r u v : ℝ}
    (hA : A = 1 + p*v) (hB : B = 1 + q*u) (hC : C = 1 + r*(u-v)) (hc : 0 < C) :
    (A/C-1, B/C-1) =
      (-r/C*u + ((p+r)/C)*v, (q-r)/C*u - (-r/C)*v) := by
  ext <;> dsimp <;> field_simp <;> nlinarith

lemma reduce_iteration {T : Triple → Triple} {X : Triple} {L : Triple → Plane} {G : Plane → Triple}
    {F : Plane → Plane} (cL : ContinuousAt L X) (cG : ContinuousAt G 0)
    (l0 : L X = 0) (g0 : G 0 = X) (pos : ∀ t, pos3 t → pos3 (T t))
    (lift : ∀ t, pos3 t → G (L t) = T t)
    (conj : ∀ t, pos3 t → L (T t) = F (L t))
    (limit : ∀ᶠ u in 𝓝 (0 : Plane), Tendsto (fun n : ℕ => F^[n] u) atTop (𝓝 0)) :
    ∀ᶠ t in 𝓝 X, pos3 t → Tendsto (fun n : ℕ => T^[n] t) atTop (𝓝 X) := by
  have ct : Tendsto L (𝓝 X) (𝓝 0) := by simpa [l0] using cL.tendsto
  filter_upwards [ct.eventually limit] with t ht
  intro pt
  have ind (n : ℕ) : pos3 (T^[n] t) ∧ L (T^[n] t) = F^[n] (L t) := by
    induction n with
    | zero => exact ⟨pt,rfl⟩
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', conj _ ih.1, ih.2]
      exact ⟨pos _ ih.1, rfl⟩
  apply (tendsto_add_atTop_iff_nat 1).mp
  have cg : Tendsto G (𝓝 0) (𝓝 X) := by simpa [g0] using cG.tendsto
  refine (cg.comp ht).congr' (Eventually.of_forall fun n => ?_)
  change G (F^[n] (L t)) = T^[n+1] t
  rw [← (ind n).2, lift _ (ind n).1, iterate_succ_apply']

lemma planar_bound {p q r : Plane → ℝ} (cp : ContinuousAt p 0) (cq : ContinuousAt q 0)
    (cr : ContinuousAt r 0) (s : |p 0*q 0 - p 0*r 0 + q 0*r 0| < 1) :
    let D := fun u : Plane => 1 + r u*(u.1-u.2)
    let A := fun u => -r u / D u
    let B := fun u => (p u + r u) / D u
    let C := fun u => (q u - r u) / D u
    ∀ᶠ u in 𝓝 (0 : Plane), Tendsto (fun n : ℕ => (planar A B C)^[n] u) atTop (𝓝 0) := by
  intro D A B C
  have cd : ContinuousAt D 0 := by unfold D; fun_prop
  have e : D 0 = 1 := by simp [D]
  have nz : D 0 ≠ 0 := by rw [e]; norm_num
  apply planar_converges (cr.neg.div cd nz) ((cp.add cr).div cd nz) ((cq.sub cr).div cd nz)
  change |(-r 0 / D 0)*(-r 0 / D 0)+((p 0+r 0) / D 0)*((q 0-r 0) / D 0)| < 1
  simp only [e, div_one]
  rw [show -r 0 * -r 0 + (p 0 + r 0)*(q 0 - r 0) = p 0*q 0 - p 0*r 0 + q 0*r 0 by ring]
  exact s


set_option maxHeartbeats 1200000 in
theorem local_convergence {a b c d e f x y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (x1 : x = mix a b y z) (y1 : y = mix c d x z) (z1 : z = mix e f x y) :
    ∀ᶠ t in 𝓝 (x,y,z), pos3 t →
      Tendsto (fun n : ℕ => (step a b c d e f)^[n] t) atTop (𝓝 (x,y,z)) := by
  let T := step a b c d e f
  let L := coord x y z
  let G := fun u => T (liftP x y z u)
  let p := fun u : Plane => slope a x y z u.2 0
  let q := fun u : Plane => slope c y x z u.1 0
  let r := fun u : Plane => slope e z x y u.1 u.2
  have cp : ContinuousAt p 0 := by
    have den : ContinuousAt (fun v : Plane => x*(y*(1+v.2)+z*(1+0))) 0 := by fun_prop
    exact (show ContinuousAt (fun _ : Plane => y*(a-x)) 0 from continuousAt_const).div den
      (by simp only [Prod.fst_zero,Prod.snd_zero,add_zero,mul_one]; positivity)
  have cq : ContinuousAt q 0 := by
    have den : ContinuousAt (fun v : Plane => y*(x*(1+v.1)+z*(1+0))) 0 := by fun_prop
    exact (show ContinuousAt (fun _ : Plane => x*(c-y)) 0 from continuousAt_const).div den
      (by simp only [Prod.fst_zero,Prod.snd_zero,add_zero,mul_one]; positivity)
  have cr : ContinuousAt r 0 := by
    have den : ContinuousAt (fun v : Plane => z*(x*(1+v.1)+y*(1+v.2))) 0 := by fun_prop
    exact (show ContinuousAt (fun _ : Plane => x*(e-z)) 0 from continuousAt_const).div den
      (by simp only [Prod.fst_zero,Prod.snd_zero,add_zero,mul_one]; positivity)
  have s := slope_bound hx hy hz (slope_interval ha hb hx hy hz x1)
    (slope_interval hc hd hy hx hz y1) (slope_interval he hf hz hx hy z1)
  have conv := planar_bound cp cq cr s
  have cl : ContinuousAt L (x,y,z) := by
    unfold L coord
    fun_prop (disch := simp [hx.ne',hy.ne',hz.ne'] <;> positivity)
  have cg : ContinuousAt G 0 := by
    unfold G T step liftP mix
    fun_prop (disch := simp [hx.ne',hy.ne',hz.ne'] <;> positivity)
  have gl : G 0 = (x,y,z) := by
    simp only [G,T,step,liftP,Prod.fst_zero,Prod.snd_zero,add_zero,mul_one,← x1,← y1,← z1]
  have pos : ∀ t, pos3 t → pos3 (T t) := fun t h =>
    ⟨positive ha hb h.2.1 h.2.2,positive hc hd h.1 h.2.2,positive he hf h.1 h.2.1⟩
  have lift : ∀ t, pos3 t → G (L t) = T t := fun _ h => restore hx hy hz a b c d e f h
  refine reduce_iteration cl cg (by simp [L,coord,hx.ne',hy.ne',hz.ne']) gl pos lift ?_ conv
  intro t ht
  let u := L t
  have pu : 0 < 1+u.1 := by
    simp only [u,L,coord]
    have := div_pos (div_pos ht.1 hx) (div_pos ht.2.2 hz)
    linarith
  have pv : 0 < 1+u.2 := by
    simp only [u,L,coord]
    have := div_pos (div_pos ht.2.1 hy) (div_pos ht.2.2 hz)
    linarith
  have A : (T t).1 / x = 1 + p u*u.2 := by
    rw [← lift t ht]
    change mix a b (y*(1+u.2)) z / x = 1 + slope a x y z u.2 0 * u.2
    simpa only [add_zero, mul_one, sub_zero] using slope_identity hx hy hz x1 pv (show (0:ℝ) < 1+0 by norm_num)
  have B : (T t).2.1 / y = 1 + q u*u.1 := by
    rw [← lift t ht]
    change mix c d (x*(1+u.1)) z / y = 1 + slope c y x z u.1 0 * u.1
    simpa only [add_zero, mul_one, sub_zero] using slope_identity hy hx hz y1 pu (show (0:ℝ) < 1+0 by norm_num)
  have C : (T t).2.2 / z = 1 + r u*(u.1-u.2) := by
    rw [← lift t ht]
    exact slope_identity hz hx hy z1 pu pv
  have H := normalize A B C (div_pos (pos t ht).2.2 hz)
  change (((T t).1 / x) / ((T t).2.2 / z) - 1, ((T t).2.1 / y) / ((T t).2.2 / z) - 1) = _
  rw [C] at H ⊢
  exact H

#print axioms local_convergence

/-- The nonzero nonnegative solution is positive and locally attracting. -/
theorem main {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    ∃ p : Triple, Sol a b c d e f p ∧ (∀ q, Sol a b c d e f q → q = p) ∧ pos3 p ∧
      ∀ᶠ t in 𝓝 p, pos3 t → Tendsto (fun n : ℕ => (step a b c d e f)^[n] t) atTop (𝓝 p) := by
  obtain ⟨x,y,z,hx,hy,hz,h1,h2,h3⟩ := existence ha hb hc hd he hf
  have H : Sol a b c d e f (x,y,z) :=
    ⟨hx.le,hy.le,hz.le,Or.inl hx.ne', (eq_div_iff (add_pos hy hz).ne').mp h1,
      (eq_div_iff (add_pos hx hz).ne').mp h2, (eq_div_iff (add_pos hx hy).ne').mp h3⟩
  exact ⟨(x,y,z), H, fun q hq => (unique_nonzero ha hb hc hd he hf).unique hq H,
    ⟨hx,hy,hz⟩, local_convergence ha hb hc hd he hf hx hy hz h1 h2 h3⟩

#print axioms main
end Quadratic
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology
noncomputable section
namespace Ruin

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : ℕ → Ω → ℝ}

def claims (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ i : Fin n, X i.val ω

def survives (X : ℕ → Ω → ℝ) (u c : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∀ m : ℕ, m ≤ n → claims X m ω ≤ u + m*c}

def laplace (P : Measure Ω) (X : ℕ → Ω → ℝ) (t : ℝ) :=
  ∫ ω, exp (-t * X 0 ω) ∂P

def rho (P : Measure Ω) (X : ℕ → Ω → ℝ) (c t : ℝ) := exp (t*c) * laplace P X t

lemma measurable_surv (hm : ∀ i, Measurable (X i)) (u c : ℝ) (n : ℕ) :
    MeasurableSet (survives X u c n) := by
  unfold survives
  simp only [Set.setOf_forall]
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (by unfold claims; fun_prop) measurable_const

lemma transform (hi : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    (hl : ∀ i, P.map (X i) = P.map (X 0)) (t : ℝ) (n : ℕ) :
    (∫ ω, exp (-t * claims X n ω) ∂P) = laplace P X t ^ n := by
  have H : iIndepFun (fun i : Fin n => X i.val) P := hi.precomp Fin.val_injective
  simp only [claims, Finset.mul_sum, Real.exp_sum]
  rw [H.integral_fun_prod_comp (f := fun _ x => exp (-t*x))
    (fun i => (hm _).aemeasurable) (fun _ => by fun_prop)]
  have he (i : Fin n) : (∫ ω, exp (-t * X i.val ω) ∂P) = laplace P X t := by
    unfold laplace
    rw [← integral_map (φ := X i.val) (f := fun x => exp (-t*x)) (hm _).aemeasurable (by fun_prop),
        hl, integral_map (hm _).aemeasurable (by fun_prop)]
  simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma survival_bound (hi : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    (hl : ∀ i, P.map (X i) = P.map (X 0)) (hn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω)
    (u c : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    P.real (survives X u c n) ≤ exp (t*u) * rho P X c t ^ n := by
  have hm' : Measurable (claims X n) := by unfold claims; fun_prop
  have hi' : Integrable (fun ω => exp (-t * claims X n ω)) P := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
    filter_upwards [ae_all_iff.mpr hn] with ω h
    have hc : 0 ≤ claims X n ω := Finset.sum_nonneg fun i _ => h i.val
    simpa [Real.norm_eq_abs, abs_of_pos (exp_pos _)] using
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hc))
  have hs := measurable_surv hm u c n
  rw [← integral_indicator_one hs]
  calc
    _ ≤ ∫ ω, exp (t*(u+n*c)) * exp (-t*claims X n ω) ∂P := by
      apply integral_mono ((integrable_const (1 : ℝ)).indicator hs) (hi'.const_mul _)
      intro ω
      by_cases h : ω ∈ survives X u c n
      · simp only [Set.indicator_of_mem h, ← Real.exp_add]
        exact Real.one_le_exp_iff.mpr (by nlinarith [mul_le_mul_of_nonneg_left (h n le_rfl) ht.le])
      · simp only [Set.indicator_of_notMem h]
        positivity
    _ = _ := by
      rw [integral_const_mul, transform hi hm hl, rho, mul_pow, ← Real.exp_nat_mul,
          ← mul_assoc, ← Real.exp_add]
      ring_nf

set_option maxHeartbeats 600000 in
lemma laplace_bound (hm : Measurable (X 0)) (hn : ∀ᵐ ω ∂P, 0 ≤ X 0 ω)
    {t M : ℝ} (ht : 0 < t) (hM : 0 < M) (h : t*M ≤ 1) :
    laplace P X t ≤ 1 - t*M/2 * P.real {ω | M < X 0 ω} := by
  let A := {ω | M < X 0 ω}
  have ma : MeasurableSet A := measurableSet_lt measurable_const hm
  have int : Integrable (fun ω => exp (-t*X 0 ω)) P := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop)
    filter_upwards [hn] with ω ho
    simp [Real.norm_eq_abs,abs_of_pos (exp_pos _),Real.exp_le_one_iff,
      mul_nonneg ht.le ho]
  have small : exp (-(t*M)) ≤ 1-t*M/2 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    calc
      _ ≤ (1+t*M)*(1-t*M/2) := by nlinarith [mul_nonneg (mul_pos ht hM).le (sub_nonneg.mpr h)]
      _ ≤ exp (t*M)*(1-t*M/2) := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (t*M)]) (by linarith)
      _ = _ := mul_comm _ _
  have ia : Integrable (fun ω => t*M/2 * A.indicator (fun _ => (1:ℝ)) ω) P :=
    ((integrable_const (1:ℝ)).indicator ma).const_mul _
  calc
    _ ≤ ∫ ω, (1:ℝ) - t*M/2 * A.indicator (fun _ => (1:ℝ)) ω ∂P := by
      apply integral_mono_ae int ((integrable_const (1:ℝ)).sub ia)
      filter_upwards [hn] with ω ho
      simp only [Pi.sub_apply]
      by_cases hw : ω ∈ A
      · rw [Set.indicator_of_mem hw, mul_one]
        exact le_trans (Real.exp_le_exp.mpr (by change M < X 0 ω at hw; nlinarith)) small
      · rw [Set.indicator_of_notMem hw,mul_zero,sub_zero]
        exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) ho)
    _ = _ := by
      rw [integral_sub (integrable_const (1:ℝ)) ia,
        integral_const_mul, integral_indicator_const (1:ℝ) ma]
      simp [A]

theorem subcritical (hm : Measurable (X 0)) (hn : ∀ᵐ ω ∂P, 0 ≤ X 0 ω)
    {c M : ℝ} (hM : 0 < M) (hheavy : 2*c < M * P.real {ω | M < X 0 ω}) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), rho P X c t < 1 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_div_pos.mpr hM))] with t ht ht'
  change 0 < t at ht
  change t < 1/M at ht'
  have b := laplace_bound hm hn ht hM ((lt_div_iff₀ hM).mp ht').le
  unfold rho
  rw [← lt_div_iff₀' (exp_pos _), one_div, ← exp_neg]
  linarith [mul_lt_mul_of_pos_left hheavy ht, Real.add_one_le_exp (-(t*c))]

#print axioms survival_bound
#print axioms subcritical

/-- The probability of first ruin at time n+1 is the mass of this set. -/
def first (X : ℕ → Ω → ℝ) (u c : ℝ) (n : ℕ) :=
  survives X u c n \ survives X u c (n+1)

theorem geometric_consequences {C r : ℝ} (hC : 0 < C) (hr : 0 ≤ r) (hr1 : r < 1)
    {u c : ℝ} (hu : 0 ≤ u) (bound : ∀ n : ℕ, P.real (survives X u c n) ≤ C*r^n) :
    (∀ᵐ ω ∂P, ∃ n : ℕ, ω ∈ first X u c n) ∧
    ∃ γ : ℝ, 0 < γ ∧ Summable (fun n : ℕ => exp (γ*(n+1)) * P.real (first X u c n)) := by
  constructor
  · rw [ae_iff]
    apply (measureReal_eq_zero_iff (by finiteness)).mp
    apply le_antisymm _ measureReal_nonneg
    have H := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).const_mul C
    rw [mul_zero] at H
    apply ge_of_tendsto H
    filter_upwards with n
    apply le_trans _ (bound n)
    refine measureReal_mono ?_
    intro ω hω
    change ¬ ∃ n, ω ∈ first X u c n at hω
    induction n with
    | zero =>
      intro m hm
      obtain rfl := Nat.eq_zero_of_le_zero hm
      simpa [claims] using hu
    | succ n ih => exact by_contra fun hn => hω ⟨n,ih,hn⟩
  · have cont : ContinuousAt (fun γ : ℝ => exp γ * r) 0 := by fun_prop
    have ev : ∀ᶠ γ in 𝓝[>] (0:ℝ), exp γ * r < 1 :=
      (cont.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hr1 : exp 0 * r < 1)))
    obtain ⟨γ,he,hγ⟩ := (ev.and (eventually_mem_nhdsWithin)).exists
    refine ⟨γ,hγ,?_⟩
    have hs := (summable_geometric_of_lt_one (mul_nonneg (exp_pos γ).le hr) he).mul_left (exp γ * C)
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (exp_pos _).le measureReal_nonneg) _ hs
    intro n
    calc
      _ ≤ exp (γ*(n+1)) * (C*r^n) := mul_le_mul_of_nonneg_left
        ((measureReal_mono Set.diff_subset).trans (bound n)) (exp_pos _).le
      _ = exp γ * C * (exp γ * r)^n := by
        rw [mul_add,mul_one,exp_add,mul_comm γ (n:ℝ),exp_nat_mul,mul_pow]
        ring

#print axioms geometric_consequences

/-- Only the eventual lower tail bound is needed. A point mass in the mixture
may increase the tail below its location without affecting this argument. -/
lemma heavy {q b c : ℝ} (hq : 0 < q) (hb : 0 < b)
    (tail : ∀ M ≥ b, q * √(b/M) ≤ P.real {ω | M < X 0 ω}) :
    ∃ M : ℝ, 0 < M ∧ 2*c < M * P.real {ω | M < X 0 ω} := by
  obtain ⟨n,hn⟩ := exists_gt (max (1:ℝ) (2*c/(q*b)))
  have hn2 := (max_lt_iff.mp hn).1
  have hn0 : 0 < n := by linarith
  have e : √(b/(b*n^2)) = 1/n := by
    rw [show b/(b*n^2) = (1/n)^2 by field_simp, Real.sqrt_sq (by positivity)]
  have l := tail (b*n^2) (le_mul_of_one_le_right hb.le (by nlinarith))
  rw [e] at l
  refine ⟨b*n^2,by positivity,?_⟩
  calc
    _ < n * (q*b) := (div_lt_iff₀ (by positivity)).mp (max_lt_iff.mp hn).2
    _ = b*n^2*(q*(1/n)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left l (by positivity)

theorem ruin {q b c u : ℝ} (hq : 0 < q) (hb : 0 < b) (hu : 0 ≤ u)
    (hi : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    (hl : ∀ i, P.map (X i) = P.map (X 0)) (hn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω)
    (tail : ∀ M ≥ b, q * √(b/M) ≤ P.real {ω | M < X 0 ω}) :
    (∀ᵐ ω ∂P, ∃ n : ℕ, ω ∈ first X u c n) ∧
    ∃ γ : ℝ, 0 < γ ∧ Summable (fun n : ℕ => exp (γ*(n+1)) * P.real (first X u c n)) := by
  obtain ⟨M,hM,h⟩ := heavy (c := c) hq hb tail
  have ev := subcritical (hm 0) (hn 0) hM h
  obtain ⟨t,he,ht⟩ := (ev.and (eventually_mem_nhdsWithin)).exists
  have nn : 0 ≤ rho P X c t := mul_nonneg (exp_pos _).le (integral_nonneg fun _ => (exp_pos _).le)
  exact geometric_consequences (exp_pos (t*u)) nn he hu (survival_bound hi hm hl hn u c ht)

#print axioms ruin
end Ruin
open scoped RealInnerProductSpace
open Submodule
noncomputable section
namespace Innovations
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Every closed span can be tested after applying a continuous linear map. -/
lemma transport {ι κ : Type} (a : ι → E) (b : κ → E) (T : E ≃ₗᵢ[ℝ] E)
    (ht : ∀ i, ∃ j, T (a i) = b j) {v : E}
    (hv : v ∈ (span ℝ (Set.range a)).topologicalClosure) :
    T v ∈ (span ℝ (Set.range b)).topologicalClosure := by
  let B := (span ℝ (Set.range b)).topologicalClosure
  have H : (span ℝ (Set.range a)).topologicalClosure ≤ B.comap T.toLinearEquiv.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      change T (a i) ∈ B
      obtain ⟨j,hj⟩ := ht i
      rw [hj]
      exact Submodule.le_topologicalClosure _ (subset_span (Set.mem_range_self _))
    · exact (isClosed_topologicalClosure _).preimage T.continuous
  exact H hv

/-- All shifts of a causal vector with nonzero leading coefficient approximate
the innovation. This avoids any almost-everywhere Fourier boundary theorem. -/
theorem cyclic (b : HilbertBasis ℤ ℝ E) (U : ℤ → E ≃ₗᵢ[ℝ] E)
    (add : ∀ i j x, U i (U j x) = U (i+j) x)
    (basis : ∀ i j, U i (b j) = b (i+j))
    (a : E) (lead : ⟪b 0, a⟫ ≠ 0) (causal : ∀ i : ℤ, i < 0 → ⟪b i, a⟫ = 0) :
    b 0 ∈ (span ℝ (Set.range fun i => U i a)).topologicalClosure := by
  let A := fun i : ℤ => U i a
  let B := fun i : ℕ => U ((i:ℤ)+1) a
  let M := (span ℝ (Set.range A)).topologicalClosure
  let N := (span ℝ (Set.range B)).topologicalClosure
  letI : CompleteSpace M := (isClosed_topologicalClosure _).completeSpace_coe
  letI : CompleteSpace N := (isClosed_topologicalClosure _).completeSpace_coe
  have zero (v : E) : U 0 v = v := (U 0).injective (by rw [add, zero_add])
  have excl : a ∉ N := by
    have H : N ≤ (innerSL ℝ (b 0)).ker := by
      apply Submodule.topologicalClosure_minimal
      · apply span_le.mpr
        rintro _ ⟨i,rfl⟩
        change ⟪b 0, U ((i:ℤ)+1) a⟫ = 0
        have h := (U ((i:ℤ)+1)).inner_map_map (b (-((i:ℤ)+1))) a
        rw [basis,add_neg_cancel,causal _ (by omega)] at h
        exact h
      · exact ContinuousLinearMap.isClosed_ker _
    exact fun h => lead (H h)
  let v := a - N.starProjection a
  have nv : v ≠ 0 := fun h => excl ((sub_eq_zero.mp h).symm ▸ N.starProjection_apply_mem a)
  let w := ‖v‖⁻¹ • v
  have nw : ‖w‖ = 1 := by simp [w,norm_smul,nv]
  have inc : N ≤ M := Submodule.topologicalClosure_mono (span_mono (by
    rintro _ ⟨i,rfl⟩
    exact ⟨(i:ℤ)+1,rfl⟩))
  have aw : a ∈ M := by
    have h : A 0 ∈ M := Submodule.le_topologicalClosure _ (subset_span (Set.mem_range_self _))
    simpa [A,zero] using h
  have wm : w ∈ M := M.smul_mem _ (M.sub_mem aw (inc (N.starProjection_apply_mem a)))
  have shifts (i : ℤ) : U i w ∈ M :=
    transport A A (U i) (fun j => ⟨i+j,add _ _ _⟩) wm
  have pos (i : ℤ) (hi : 0 < i) : U i w ∈ N := by
    have aa : U i a ∈ N := by
      apply Submodule.le_topologicalClosure
      apply subset_span
      refine ⟨(i-1).toNat,?_⟩
      unfold B
      rw [show ((i-1).toNat : ℤ)+1 = i by omega]
    have bb : U i (N.starProjection a) ∈ N := by
      apply transport B B (U i) _ (N.starProjection_apply_mem a)
      intro j
      refine ⟨i.toNat+j,?_⟩
      unfold B
      rw [add, show i + ((j:ℤ)+1) = ((i.toNat+j : ℕ):ℤ)+1 by omega]
    unfold w v
    rw [map_smul,map_sub]
    exact N.smul_mem _ (N.sub_mem aa bb)
  have orth (i j : ℤ) (h : i < j) : ⟪U i w, U j w⟫ = 0 := by
    have e : ⟪w,U (j-i) w⟫ = 0 := by
      rw [show w = ‖v‖⁻¹ • v from rfl, real_inner_smul_left]
      exact mul_eq_zero_of_right _ (N.starProjection_inner_eq_zero a _ (pos _ (by omega)))
    rw [← (U i).inner_map_map w (U (j-i) w), add, show i+(j-i)=j by omega] at e
    exact e
  have ortho : Orthonormal ℝ (fun i => U i w) := by
    refine ⟨fun i => ((U i).norm_map _).trans nw, fun i j hij => ?_⟩
    rcases lt_or_gt_of_ne hij with h|h
    · exact orth i j h
    · exact inner_eq_zero_symm.mp (orth j i h)
  have proj (i : ℤ) : ⟪U i w, M.starProjection (b 0)⟫ = ⟪b (-i),w⟫ := by
    have h := M.starProjection_inner_eq_zero (b 0) _ (shifts i)
    rw [inner_sub_left,sub_eq_zero] at h
    rw [real_inner_comm,h.symm,← (U i).inner_map_map (b (-i)) w,basis,add_neg_cancel]
  have z := ortho.tsum_inner_products_le (M.starProjection (b 0))
  simp only [proj] at z
  have ts := (Equiv.neg ℤ).tsum_eq (fun i => ‖⟪b i,w⟫‖^2)
  change ∑' i : ℤ, ‖⟪b (-i),w⟫‖^2 = _ at ts
  rw [ts,b.tsum_norm_inner_sq,nw] at z
  apply (M.mem_iff_norm_starProjection _).mpr
  have py := M.norm_sq_eq_add_norm_sq_starProjection (b 0)
  rw [b.orthonormal.1 0] at py ⊢
  nlinarith [norm_nonneg (M.starProjection (b 0)),sq_nonneg ‖Mᗮ.starProjection (b 0)‖]

#print axioms cyclic

theorem dense (b : HilbertBasis ℤ ℝ E) (U : ℤ → E ≃ₗᵢ[ℝ] E)
    (add : ∀ i j x, U i (U j x) = U (i+j) x)
    (basis : ∀ i j, U i (b j) = b (i+j))
    (a : E) (lead : ⟪b 0, a⟫ ≠ 0) (causal : ∀ i : ℤ, i < 0 → ⟪b i, a⟫ = 0) :
    (span ℝ (Set.range fun i => U i a)).topologicalClosure = ⊤ := by
  let A := fun i : ℤ => U i a
  apply eq_top_iff.mpr
  rw [← b.dense_span]
  refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_topologicalClosure _)
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  have H := transport A A (U i) (fun j => ⟨i+j,add _ _ _⟩) (cyclic b U add basis a lead causal)
  rw [basis,add_zero] at H
  exact H

/-- A continuous statistic of a finite linear combination is shift invariant
on the filtered process iff it is shift invariant on the innovations.
Take the squared norm for covariance, or the characteristic functional for laws. -/
def invariant {Y : Type} (U : ℤ → E ≃ₗᵢ[ℝ] E) (a : E) (f : E → Y) : Prop :=
  ∀ k : ℤ, ∀ v ∈ span ℝ (Set.range fun i => U i a), f (U k v) = f v

theorem transfer {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (b : HilbertBasis ℤ ℝ E) (U : ℤ → E ≃ₗᵢ[ℝ] E)
    (add : ∀ i j x, U i (U j x) = U (i+j) x)
    (basis : ∀ i j, U i (b j) = b (i+j))
    (a : E) (lead : ⟪b 0, a⟫ ≠ 0) (causal : ∀ i : ℤ, i < 0 → ⟪b i, a⟫ = 0)
    (f : E → Y) (hf : Continuous f) : invariant U a f ↔ invariant U (b 0) f := by
  have extend (x : E) (h : (span ℝ (Set.range fun i => U i x)).topologicalClosure = ⊤)
      (H : invariant U x f) (k : ℤ) (v : E) : f (U k v) = f v := by
    have cl := isClosed_eq (hf.comp (U k).continuous) hf
    have hv : v ∈ (span ℝ (Set.range fun i => U i x)).topologicalClosure := by rw [h]; trivial
    exact closure_minimal (s := (span ℝ (Set.range fun i => U i x) : Set E))
      (fun z hz => H k z hz) cl hv
  constructor
  · exact fun h k v _ => extend a (dense b U add basis a lead causal) h k v
  · exact fun h k v _ => extend (b 0) (by simp only [basis,add_zero]; exact b.dense_span) h k v

#print axioms transfer
end Innovations

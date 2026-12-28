import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Noisy block comparison for finite Rényi orders away from one. -/
noncomputable section
namespace Rate
open Filter Topology
variable {α : Type*} [Fintype α] {q : ℝ}

def Z (q : ℝ) (p : α → ℝ) : ℝ := ∑ x, p x ^ q
def H (q : ℝ) (p : α → ℝ) := Real.log (Z q p) / (1 - q)
def bit (d : ℝ) (b : Bool) : ℝ := if b then d else 1 - d
def cost (q d : ℝ) := q / |1-q| * ((1-2*d)^2 / (2*d^2))

theorem noise_zero (hq : 0 < q) :
    Tendsto (fun d => H q (bit d)) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun d : ℝ => d ^ q + (1-d) ^ q) 0 :=
    (continuousAt_id.rpow_const (Or.inr hq.le)).add
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hq.le))
  have hl := (hc.log (by simp [Real.zero_rpow hq.ne'])).div_const (1-q)
  simpa [ContinuousAt, H, Z, Fintype.sum_bool, bit, Real.zero_rpow hq.ne'] using
    hl.continuousWithinAt (s := Set.Ioi 0) |>.tendsto

variable [Nonempty α]

private theorem Zpos {p : α → ℝ} (hp : ∀ x, 0 < p x) (q : ℝ) : 0 < Z q p :=
  Finset.sum_pos (fun x _ => Real.rpow_pos_of_pos (hp x) _) Finset.univ_nonempty

private theorem logZ_le (hq : 0 < q) {p r : α → ℝ} {u : ℝ}
    (hp : ∀ x, 0 < p x) (hr : ∀ x, 0 < r x)
    (hu : ∀ x, Real.log (p x) - Real.log (r x) ≤ u) :
    Real.log (Z q p) ≤ q*u + Real.log (Z q r) := by
  have hz : Z q p ≤ Real.exp (q*u) * Z q r := by
    unfold Z
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Real.rpow_def_of_pos (hp x), Real.rpow_def_of_pos (hr x), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right (hu x) hq.le])
  simpa only [Real.log_mul (Real.exp_pos _).ne' (Zpos hr q).ne', Real.log_exp] using
    Real.log_le_log (Zpos hp q) hz

theorem atom_compare (hq : 0 < q) {p r : α → ℝ} {u : ℝ}
    (hp : ∀ x, 0 < p x) (hr : ∀ x, 0 < r x)
    (hu : ∀ x, |Real.log (p x) - Real.log (r x)| ≤ u) :
    |H q p - H q r| ≤ q / |1-q| * u := by
  have h : |Real.log (Z q p) - Real.log (Z q r)| ≤ q*u := by
    have a := logZ_le hq hp hr (u := u) fun x => (abs_le.mp (hu x)).2
    have b := logZ_le hq hr hp (u := u) fun x => by linarith [(abs_le.mp (hu x)).1]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  unfold H
  rw [← sub_div, abs_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (abs_nonneg _)

/-- The two increments are in the same interval. Only one noise term survives. -/
theorem finite_cut (hq : 0 < q) {p r P R : α → ℝ} {N d E : ℝ}
    (hN : 0 < N) (hp : ∀ x, 0 < P x) (hr : ∀ x, 0 < R x)
    (left : H q P - H q p ∈ Set.Icc 0 (N * H q (bit d)))
    (right : H q R - H q r ∈ Set.Icc 0 (N * H q (bit d)))
    (cut : ∀ x, |Real.log (P x) - Real.log (R x)| ≤
      N * ((1-2*d)^2 / (2*d^2)) * E) :
    |H q p / N - H q r / N| ≤ H q (bit d) + cost q d * E := by
  have a := abs_le.mp (atom_compare hq hp hr cut)
  rw [← sub_div, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  unfold cost
  rcases left with ⟨l₁,l₂⟩
  rcases right with ⟨r₁,r₂⟩
  exact abs_le.mpr ⟨by linarith only [a.1,l₂,r₁], by linarith only [a.2,l₁,r₂]⟩

variable {k : ℕ}
abbrev Shift (k : ℕ) := Fin k → ℤ
def overlap (m : ℕ) (u : Shift k) : ℝ :=
  ∏ j, max (1 - |(u j : ℝ)| / m) 0
def tail (w : Shift k → ℝ) (m : ℕ) : ℝ :=
  ∑' u, w u * (1 - overlap m u)

theorem overlap_one (u : Shift k) : Tendsto (fun m => overlap m u) atTop (𝓝 1) := by
  have h (j : Fin k) :
      Tendsto (fun m : ℕ => max (1 - |(u j : ℝ)| / m) 0) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat |(u j : ℝ)|)).max
        (tendsto_const_nhds (x := (0:ℝ)))
  simpa [overlap] using tendsto_finsetProd Finset.univ (fun j _ => h j)

theorem tail_zero {w : Shift k → ℝ} (hw : Summable w) (pos : ∀ u, 0 ≤ w u) :
    Tendsto (tail w) atTop (𝓝 0) := by
  suffices Tendsto (tail w) atTop (𝓝 (∑' _ : Shift k, (0:ℝ))) by simpa
  refine tendsto_tsum_of_dominated_convergence (f := fun m u => w u * (1-overlap m u))
    (g := fun _ => 0) hw (fun u => ?_) (.of_forall fun m u => ?_)
  · simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (overlap_one u)).const_mul (w u)
  · have lo : 0 ≤ overlap m u := Finset.prod_nonneg fun _ _ => le_max_right _ _
    have hi : overlap m u ≤ 1 := Finset.prod_le_one₀ (fun _ _ => le_max_right _ _)
      (fun j _ => max_le (sub_le_self _ (by positivity)) zero_le_one)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pos u) (sub_nonneg.mpr hi))]
    exact mul_le_of_le_one_right (pos u) (sub_le_self _ lo)

def err (q d e : ℝ) := H q (bit d) + cost q d * e

/-- Eventual upper bounds, avoiding limsup conventions for unbounded sequences. -/
def Tracks (b c : ℝ → ℝ) (e B X : ℕ → ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → d < 1/2 → ∀ m : ℕ, 0 < m → ∀ η : ℝ, 0 < η →
    ∀ᶠ n in atTop, |X n - B m| ≤ b d + c d * e m + η

private theorem small {b c : ℝ → ℝ} (hb₀ : Tendsto b (𝓝[>] 0) (𝓝 0)) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < 1/2 ∧ ∀ᶠ m in atTop, 0 < m ∧ b d + c d * e m < ε := by
  have hi : ∀ᶠ d : ℝ in 𝓝[>] 0, d ∈ Set.Ioo 0 (1/2) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨d,⟨hd,hd'⟩,hb⟩ := (hi.and (hb₀.eventually (gt_mem_nhds hε))).exists
  refine ⟨d,hd,hd',(eventually_gt_atTop 0).and ?_⟩
  have ht : Tendsto (fun m => b d + c d * e m) atTop (𝓝 (b d)) := by
    simpa using (he.const_mul (c d)).const_add (b d)
  exact ht.eventually (gt_mem_nhds hb)

theorem common_limit {b c : ℝ → ℝ} (hb₀ : Tendsto b (𝓝[>] 0) (𝓝 0)) {e B X : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hx : Tracks b c e B X) :
    ∃! L : ℝ, Tendsto B atTop (𝓝 L) ∧
      (∀ Y, Tracks b c e B Y → Tendsto Y atTop (𝓝 L)) ∧
      ∀ d : ℝ, 0 < d → d < 1/2 → ∀ m : ℕ, 0 < m → |L - B m| ≤ b d + c d * e m := by
  have hc : CauchySeq X := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨d,hd,hd',hm⟩ := small (c := c) hb₀ he (show 0 < ε/4 by positivity)
    obtain ⟨m,hm₀,hm₁⟩ := hm.exists
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hx d hd hd' m hm₀ (ε/4) (by positivity))
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_sub_le (X i) (B m) (X j)) (by
      rw [abs_sub_comm (B m)]
      linarith [hN i hi, hN j hj])
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
  have bound (d : ℝ) (hd : 0 < d) (hd' : d < 1/2) (m : ℕ) (hm : 0 < m) :
      |L - B m| ≤ b d + c d * e m := by
    apply le_of_forall_pos_le_add
    intro η hη
    exact le_of_tendsto (hL.sub_const (B m)).abs (hx d hd hd' m hm η hη)
  have hB : Tendsto B atTop (𝓝 L) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨d,hd,hd',hm⟩ := small (c := c) hb₀ he hε
    filter_upwards [hm] with m h
    rw [Real.dist_eq, abs_sub_comm]
    exact (bound d hd hd' m h.1).trans_lt h.2
  refine ⟨L, ⟨hB, ?_, bound⟩, fun y hy => tendsto_nhds_unique hy.1 hB⟩
  intro Y hy
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd,hd',hm⟩ := small (c := c) hb₀ he (show 0 < ε/3 by positivity)
  obtain ⟨m,hm₀,hm₁⟩ := hm.exists
  filter_upwards [hy d hd hd' m hm₀ (ε/3) (by positivity)] with n hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_sub_le (Y n) (B m) L) (by
    rw [abs_sub_comm (B m)]
    linarith [bound d hd hd' m hm₀])

structure Sample where
  N : ℕ
  positive : 0 < N
  law : (Fin N → Bool) → ℝ

def rate (q : ℝ) (s : Sample) := H q s.law / s.N

/-- Finite data needed from the kernel argument. r is the unnoised block law.
    a is the leftover fraction, V the energy per row. -/
def Cut (q d e b a V : ℝ) (s : Sample) : Prop :=
  ∃ r P R : (Fin s.N → Bool) → ℝ,
    (∀ x, 0 < P x) ∧ (∀ x, 0 < R x) ∧
    H q P - H q s.law ∈ Set.Icc 0 (s.N * H q (bit d)) ∧
    H q R - H q r ∈ Set.Icc 0 (s.N * H q (bit d)) ∧
    (∀ x, |Real.log (P x) - Real.log (R x)| ≤
      s.N * ((1-2*d)^2 / (2*d^2)) * (e + a*V)) ∧
    |H q r / s.N - b| ≤ a * Real.log 2

theorem finite_block (hq : 0 < q) {d e b a V : ℝ} {s : Sample}
    (cut : Cut q d e b a V s) :
    |rate q s - b| ≤ err q d e + a * (cost q d * V + Real.log 2) := by
  obtain ⟨r,P,R,hp,hr,l,h,u,t⟩ := cut
  have cmp := finite_cut hq (Nat.cast_pos.mpr s.positive) hp hr l h u
  unfold rate err
  exact (abs_sub_le _ (H q r / s.N) _).trans (by linarith only [cmp,t])

def Admissible (q : ℝ) (w : Shift k → ℝ) (B : ℕ → ℝ) (s : ℕ → Sample) : Prop :=
  ∀ d : ℝ, 0 < d → d < 1/2 → ∀ m : ℕ, 0 < m →
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Cut q d (tail w m) (B m) (a n) (∑' u, w u) (s n)

theorem tracks_rate (hq : 0 < q) {w : Shift k → ℝ} {B : ℕ → ℝ} {s : ℕ → Sample}
    (hs : Admissible q w B s) : Tracks (fun d => H q (bit d)) (cost q) (tail w) B (fun n => rate q (s n)) := by
  intro d hd hd' m hm η hη
  obtain ⟨a,ha,hcut⟩ := hs d hd hd' m hm
  let C := cost q d * (∑' u, w u) + Real.log 2
  have ht : Tendsto (fun n => a n * C) atTop (𝓝 0) := by simpa using ha.mul_const C
  filter_upwards [hcut, ht.eventually (gt_mem_nhds hη)] with n hn hn'
  exact (finite_block hq hn).trans (add_le_add le_rfl hn'.le)

/-- A single admissible sequence suffices. No boundedness or compactness assumption. -/
theorem entropy_rate (hq : 0 < q) (_hne : q ≠ 1)
    {w : Shift k → ℝ} (hw : Summable w) (pos : ∀ u, 0 ≤ w u)
    {B : ℕ → ℝ} {s : ℕ → Sample} (hs : Admissible q w B s) :
    ∃! L : ℝ, Tendsto B atTop (𝓝 L) ∧
      (∀ t, Admissible q w B t → Tendsto (fun n => rate q (t n)) atTop (𝓝 L)) ∧
      ∀ d : ℝ, 0 < d → d < 1/2 → ∀ m : ℕ, 0 < m →
        |L - B m| ≤ H q (bit d) + cost q d * tail w m := by
  obtain ⟨L,⟨hB,hall,hbound⟩,_⟩ :=
    common_limit (noise_zero hq) (tail_zero hw pos) (tracks_rate hq hs)
  exact ⟨L, ⟨hB, fun t ht => hall _ (tracks_rate hq ht), hbound⟩,
    fun y hy => tendsto_nhds_unique hy.1 hB⟩

theorem trace_bound {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    |(M * M).trace.re| ≤ ∑ i, ∑ j, ‖M i j‖^2 := by
  apply (Complex.abs_re_le_norm _).trans
  change ‖∑ i, (M * M) i i‖ ≤ _
  simp only [Matrix.mul_apply]
  calc
    _ ≤ ∑ i, ∑ j, ‖M i j * M j i‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, (‖M i j‖^2 + ‖M j i‖^2) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      linarith [sq_nonneg (‖M i j‖ - ‖M j i‖)]
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => ‖M j i‖^2)]
      ring

/-- Twice integrate the bound, using a quadratic majorant on the second pass. -/
theorem quadratic {f g h : ℝ → ℝ} {C : ℝ}
    (df : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt g (h t) t)
    (start : g 0 = 0) (bound : ∀ t ∈ Set.Ico (0:ℝ) 1, |h t| ≤ C) :
    |f 1 - f 0| ≤ C / 2 := by
  have hg := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := h)
    (a := 0) (b := 1) (C := C) (fun t ht => (dg t ht).hasDerivWithinAt)
    (fun t ht => by simpa [Real.norm_eq_abs] using bound t ht)
  have hb (t : ℝ) : HasDerivAt (fun x : ℝ => C / 2 * x^2) (C*t) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul (C/2) using 1
    ring
  have df' (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (fun x => f x - f 0) (g t) t := (df t ht).sub_const _
  have hx := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun x => f x - f 0) (f' := g) (a := 0) (b := 1)
    (fun t ht => (df' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (df' t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp) hb (fun t ht => by simpa [start] using hg t (Set.Ico_subset_Icc_self ht))
    (x := 1) (by simp)
  simpa [Real.norm_eq_abs] using hx

/-- Jacobi's identities and an energy bound are inputs, not determinant claims. -/
theorem jacobi_cut {ι : Type*} [Fintype ι] {f g : ℝ → ℝ} {M : ℝ → Matrix ι ι ℂ}
    {U : ℝ} (df : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt g (-((M t * M t).trace.re)) t)
    (start : g 0 = 0)
    (energy : ∀ t ∈ Set.Ico (0:ℝ) 1, (∑ i, ∑ j, ‖M t i j‖^2) ≤ 2*U) :
    |f 1 - f 0| ≤ U := by
  have hn (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) : |-((M t * M t).trace.re)| ≤ 2*U := by
    rw [abs_neg]
    exact (trace_bound _).trans (energy t ht)
  linarith only [quadratic df dg start hn]

end Rate
#check Rate.entropy_rate
#check Rate.jacobi_cut
#print axioms Rate.noise_zero
#print axioms Rate.tail_zero
#print axioms Rate.atom_compare
#print axioms Rate.finite_cut
#print axioms Rate.finite_block
#print axioms Rate.common_limit
#print axioms Rate.entropy_rate
#print axioms Rate.trace_bound
#print axioms Rate.quadratic
#print axioms Rate.jacobi_cut

namespace Rate
open Filter Topology

/-- Leftover points in incomplete tiles have a witness among finitely many shifts.
    The boundary hypothesis is the one-sided Følner condition. -/
theorem leftover_zero {k : ℕ} (F R : ℕ → Finset (Shift k)) (D : Finset (Shift k))
    (boundary : ∀ u ∈ D, Tendsto (fun n =>
      (((F n).filter (fun x => x + u ∉ F n)).card : ℝ) / (F n).card) atTop (𝓝 0))
    (witness : ∀ n, ∀ x ∈ R n, x ∈ F n ∧ ∃ u ∈ D, x + u ∉ F n) :
    Tendsto (fun n => ((R n).card : ℝ) / (F n).card) atTop (𝓝 0) := by
  let A (n : ℕ) (u : Shift k) := (F n).filter (fun x => x + u ∉ F n)
  have ht : Tendsto (fun n => ∑ u ∈ D, ((A n u).card : ℝ) / (F n).card) atTop (𝓝 0) := by
    simpa [A] using tendsto_finsetSum D boundary
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro n
    change (0:ℝ) ≤ ((R n).card : ℝ) / (F n).card
    positivity
  · intro n
    have hs : R n ⊆ D.biUnion (A n) := by
      intro x hx
      obtain ⟨h,u,hu,ho⟩ := witness n x hx
      exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr ⟨h,ho⟩⟩
    have h := (Finset.card_le_card hs).trans Finset.card_biUnion_le
    simp only [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast h

variable {ι β : Type*} [Fintype ι]

theorem trace_start (block : ι → β) (A B : Matrix ι ι ℂ)
    (diag : ∀ i j, block i ≠ block j → A i j = 0)
    (off : ∀ i j, block i = block j → B i j = 0) : (A * B).trace = 0 := by
  change (∑ i, (A * B) i i) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : block i = block j
  · rw [off j i h.symm, mul_zero]
  · rw [diag i j h, zero_mul]

/-- Apply an inverse bound to each column, then the HS budget for K-L. -/
theorem energy_of_columns (A B : Matrix ι ι ℂ) {d N E : ℝ} (hd : 0 < d)
    (inv : ∀ v : ι → ℂ, d^2 * (∑ i, ‖∑ j, A i j * v j‖^2) ≤ ∑ j, ‖v j‖^2)
    (budget : (∑ i, ∑ j, ‖B i j‖^2) ≤ (1-2*d)^2 * (N * E)) :
    (∑ i, ∑ j, ‖(A * B) i j‖^2) ≤ 2 * (N * ((1-2*d)^2 / (2*d^2)) * E) := by
  have hb : d^2 * (∑ i, ∑ j, ‖(A * B) i j‖^2) ≤ ∑ i, ∑ j, ‖B i j‖^2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => inv (fun i => B i j)
  apply le_of_mul_le_mul_left _ (pow_pos hd 2)
  exact (hb.trans budget).trans_eq (by field_simp)

end Rate
#print axioms Rate.leftover_zero
#print axioms Rate.trace_start
#print axioms Rate.energy_of_columns

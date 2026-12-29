import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Logic.Function.Iterate

/-!
# A finite cone test for all transfer lengths

In the notation of the finite cone test in §7 of Sinity,
*How dense can a finitely dependent hard-core process be?*, our `P n` is
`F (n+1)`. We use a polynomial identity on the intermediate space directly.
No determinant, dimension assumption or entrywise sign condition is needed.
-/

noncomputable section
namespace HardCoreTransfer.ConeShift

variable {V E : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup E] [Module ℝ E] {ι : Type*}

/-- Algebraic cone, with no topological or pointedness requirement. -/
structure IsCone (K : Set V) : Prop where
  zero : (0 : V) ∈ K
  add : ∀ {x y}, x ∈ K → y ∈ K → x + y ∈ K
  smul : ∀ {a : ℝ} {x}, 0 ≤ a → x ∈ K → a • x ∈ K

/-- The least cone containing the given rays. -/
def span (r : ι → V) : Set V :=
  {x | ∀ K : Set V, IsCone K → (∀ i, r i ∈ K) → x ∈ K}

/-- Sparse linear combination. Repeated indices are allowed. -/
def mix (f : ι → V) : List (ι × ℝ) → V
  | [] => 0
  | (i, a) :: t => a • f i + mix f t

def P (B : E →ₗ[ℝ] E) (U : V →ₗ[ℝ] E) (R : E →ₗ[ℝ] V) (n : ℕ) (v : V) : V :=
  R ((B^[n]) (U v))

def diff (c : ℝ) (f : ℕ → V) (n : ℕ) : V := f (n + 1) - c • f n

def Y (B : E →ₗ[ℝ] E) (U : V →ₗ[ℝ] E) (R : E →ₗ[ℝ] V)
    (c : ℝ) (n : ℕ) (v : V) : V :=
  diff c (fun i => P B U R i v) n

/-- A pointwise operator identity. The last allowed power index is ℓ,
whereas the last allowed difference index is ℓ-1. -/
structure Shift (B : E →ₗ[ℝ] E) (ℓ : ℕ) (c : ℝ) where
  alpha : List (ℕ × ℝ)
  beta : List (ℕ × ℝ)
  nonneg : 0 ≤ c
  powers : ∀ t ∈ alpha, t.1 ≤ ℓ ∧ 0 ≤ t.2
  diffs : ∀ t ∈ beta, t.1 < ℓ ∧ 0 ≤ t.2
  identity : ∀ x : E, diff c (fun i => (B^[i]) x) ℓ =
    mix (fun i => (B^[i]) x) alpha + mix (diff c (fun i => (B^[i]) x)) beta

variable {K : Set V} {r : ι → V} {B : E →ₗ[ℝ] E} {U : V →ₗ[ℝ] E}
  {R : E →ₗ[ℝ] V} {c : ℝ} {ℓ N : ℕ}

theorem span_cone (r : ι → V) : IsCone (span r) where
  zero := fun _ h _ => h.zero
  add hx hy := fun S h hr => h.add (hx S h hr) (hy S h hr)
  smul ha hx := fun S h hr => h.smul ha (hx S h hr)

theorem ray_mem (r : ι → V) (i : ι) : r i ∈ span r :=
  fun _ _ hr => hr i

theorem IsCone.preimage (h : IsCone K) (f : E →ₗ[ℝ] V) :
    IsCone {x | f x ∈ K} where
  zero := show f 0 ∈ K by rw [map_zero]; exact h.zero
  add {x y} hx hy := show f (x + y) ∈ K by rw [map_add]; exact h.add hx hy
  smul {a x} ha hx := show f (a • x) ∈ K by rw [map_smul]; exact h.smul ha hx

theorem IsCone.iterate (h : IsCone K) (f : V →ₗ[ℝ] V) (n : ℕ) :
    IsCone {x | (f^[n]) x ∈ K} := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.preimage f

theorem nonneg_on_span (w : V →ₗ[ℝ] ℝ) (hw : ∀ i, 0 ≤ w (r i))
    (v : V) (hv : v ∈ span r) : 0 ≤ w v := by
  have h : IsCone {a : ℝ | 0 ≤ a} :=
    ⟨show (0 : ℝ) ≤ 0 from le_rfl, fun {x y} hx hy => show 0 ≤ x + y from add_nonneg hx hy,
      fun {a x} ha hx => show 0 ≤ a * x from mul_nonneg ha hx⟩
  exact hv _ (h.preimage w) hw

theorem IsCone.mix_mem (h : IsCone K) (f : ι → V) (s : List (ι × ℝ))
    (hs : ∀ t ∈ s, f t.1 ∈ K ∧ 0 ≤ t.2) : mix f s ∈ K := by
  induction s with
  | nil => exact h.zero
  | cons t s ih =>
    obtain ⟨hx, ha⟩ := hs t List.mem_cons_self
    exact h.add (h.smul ha hx) (ih fun u hu => hs u (List.mem_cons_of_mem _ hu))

theorem IsCone.unscale (h : IsCone K) {d : ℝ} (hd : 0 < d) {x : V}
    (hx : d • x ∈ K) : x ∈ K := by
  have hm := h.smul (inv_nonneg.mpr hd.le) hx
  rwa [inv_smul_smul₀ hd.ne'] at hm

/-- A positive common denominator can be left on the target vector. -/
theorem mem_of_scaled_mix {v : V} {d : ℝ} (hd : 0 < d)
    (s : List (ι × ℝ)) (hs : ∀ t ∈ s, 0 ≤ t.2)
    (he : d • v = mix r s) : v ∈ span r := by
  have hm := (span_cone r).mix_mem r s fun t ht => ⟨ray_mem r _, hs t ht⟩
  rw [← he] at hm
  exact (span_cone r).unscale hd hm

theorem map_mix (R : E →ₗ[ℝ] V) (f : ι → E) (s : List (ι × ℝ)) :
    R (mix f s) = mix (fun i => R (f i)) s := by
  induction s with
  | nil => exact map_zero R
  | cons t s ih => simp only [mix, map_add, map_smul, ih]

/-- Evaluate the identity at the already shifted input and apply the readout. -/
theorem Shift.recurrence (h : Shift B ℓ c) (U : V →ₗ[ℝ] E) (R : E →ₗ[ℝ] V)
    (n : ℕ) (v : V) :
    Y B U R c (n + ℓ) v =
      mix (fun i => P B U R (n + i) v) h.alpha +
      mix (fun j => Y B U R c (n + j) v) h.beta := by
  have eq := congrArg R (h.identity ((B^[n]) (U v)))
  have shift (i : ℕ) : (B^[i]) ((B^[n]) (U v)) = (B^[n + i]) (U v) := by
    rw [← Function.iterate_add_apply, Nat.add_comm i n]
  simp only [diff, shift, map_add, map_mix, map_sub, map_smul, ← Nat.add_assoc] at eq
  exact eq

/-- Extend the verified prefix for one input. At a cutoff m the first
new difference has index m-1 and supplies the next value at m. -/
theorem Shift.tail (h : Shift B ℓ c) (hK : IsCone K) (hN : ℓ < N) (v : V)
    (hp : ∀ i < N, P B U R i v ∈ K)
    (hy : ∀ j, N - 1 - ℓ ≤ j → j < N - 1 → Y B U R c j v ∈ K) :
    (∀ i, P B U R i v ∈ K) ∧ (∀ j, N - 1 - ℓ ≤ j → Y B U R c j v ∈ K) := by
  have extend (k : ℕ) :
      (∀ i < N + k, P B U R i v ∈ K) ∧
      (∀ j, N - 1 - ℓ ≤ j → j < N + k - 1 → Y B U R c j v ∈ K) := by
    induction k with
    | zero => exact ⟨hp, hy⟩
    | succ k ih =>
      let n := N + k - 1 - ℓ
      have nextY : Y B U R c (N + k - 1) v ∈ K := by
        rw [show N + k - 1 = n + ℓ by omega, h.recurrence]
        apply hK.add
        · apply hK.mix_mem
          intro t ht
          obtain ⟨hi, ha⟩ := h.powers t ht
          exact ⟨ih.1 _ (by omega), ha⟩
        · apply hK.mix_mem
          intro t ht
          obtain ⟨hj, hb⟩ := h.diffs t ht
          exact ⟨ih.2 _ (by omega) (by omega), hb⟩
      constructor
      · intro i hi
        by_cases hi' : i < N + k
        · exact ih.1 i hi'
        have hv := hK.add nextY (hK.smul h.nonneg (ih.1 (N + k - 1) (by omega)))
        unfold Y diff at hv
        rwa [sub_add_cancel, show N + k - 1 + 1 = i by omega] at hv
      · intro j hj hj'
        by_cases hj'' : j < N + k - 1
        · exact ih.2 j hj hj''
        rw [show j = N + k - 1 by omega]
        exact nextY
  exact ⟨fun i => (extend i).1 i (by omega),
    fun j hj => (extend (j + 1)).2 j hj (by omega)⟩

/-- Only the finite tests on rays are needed. The conclusion has the
unbundled form used for an invariant set in a linear realization. -/
theorem Shift.preserves (h : Shift B ℓ c) (hN : ℓ < N)
    (hp : ∀ n < N, ∀ i, P B U R n (r i) ∈ span r)
    (hy : ∀ n, N - 1 - ℓ ≤ n → n < N - 1 → ∀ i, Y B U R c n (r i) ∈ span r) :
    ∀ (n : ℕ) (v : V), v ∈ span r → R ((B^[n]) (U v)) ∈ span r := by
  intro n v hv
  apply hv _ ((((span_cone r).preimage R).iterate B n).preimage U)
  intro i
  exact (h.tail (span_cone r) hN (r i) (fun m hm => hp m hm i)
    (fun m hl hu => hy m hl hu i)).1 n

/-- Indices for the difference coefficients, in certificate order. -/
def fourSupport : List ℕ := [0, 1, 2, 5, 7, 8, 19, 20]

/-- The power coefficient is at index 2. Only eight difference coefficients
are read. The identity can be checked on the intermediate space alone. -/
def sparse24 (B : E →ₗ[ℝ] E) (c : ℝ) (hc : 0 ≤ c) (a : ℝ) (b : ℕ → ℝ)
    (ha : 0 ≤ a) (hb : ∀ j ∈ fourSupport, 0 ≤ b j)
    (he : ∀ x : E, diff c (fun i => (B^[i]) x) 24 =
      a • ((B^[2]) x) + mix (diff c (fun i => (B^[i]) x))
        (fourSupport.map fun j => (j, b j))) :
    Shift B 24 c where
  alpha := [(2, a)]
  beta := fourSupport.map fun j => (j, b j)
  nonneg := hc
  powers := by
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨show 2 ≤ 24 by decide, ha⟩
  diffs := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    have bound : ∀ k ∈ fourSupport, k < 24 := by decide
    exact ⟨bound j hj, hb j hj⟩
  identity := by
    intro x
    simpa only [mix, add_zero] using he x

/-- Specialization to the four-coordinate test. With 213 rays there are
(69 + 24) × 213 = 19809 generator tests. The zero return is automatic. -/
theorem preserves70 (h : Shift B 24 c) (hRU : ∀ v, R (U v) = 0)
    (hp : ∀ n, 1 ≤ n → n ≤ 69 → ∀ i, P B U R n (r i) ∈ span r)
    (hy : ∀ n, 45 ≤ n → n ≤ 68 → ∀ i, Y B U R c n (r i) ∈ span r) :
    ∀ (n : ℕ) (v : V), v ∈ span r → R ((B^[n]) (U v)) ∈ span r := by
  apply h.preserves (N := 70) (by decide)
  · intro n hn i
    cases n with
    | zero =>
      change R (U (r i)) ∈ span r
      rw [hRU]
      exact (span_cone r).zero
    | succ n => exact hp _ (by omega) (by omega) i
  · intro n hl hu i
    exact hy n (by omega) (by omega) i

/-- The unscaled test at multiplier 1/4. -/
theorem four_preserves (h : Shift B 24 (1 / 4)) (hRU : ∀ v, R (U v) = 0)
    (hp : ∀ n, 1 ≤ n → n ≤ 69 → ∀ i, P B U R n (r i) ∈ span r)
    (hy : ∀ n, 45 ≤ n → n ≤ 68 → ∀ i, Y B U R (1 / 4) n (r i) ∈ span r) :
    ∀ (n : ℕ) (v : V), v ∈ span r → R ((B^[n]) (U v)) ∈ span r :=
  preserves70 h hRU hp hy

/-! ## Scaled input

Put X = S B and Q = S R. The sparse identity and both panels can then
be supplied without division. All equalities are over the reals, so an
integer checker still has to justify its casts and matrix actions.
-/

def scaledDiff (S : ℝ) (f : ℕ → V) (n : ℕ) : V :=
  (4 : ℝ) • f (n + 1) - S • f n

private theorem four_pos : (0 : ℝ) < 4 := by exact_mod_cast (show (0 : ℕ) < 4 by decide)

theorem scaledDiff_eq (S : ℝ) (f : ℕ → V) (n : ℕ) :
    scaledDiff S f n = (4 : ℝ) • diff (S / 4) f n := by
  rw [scaledDiff, diff, smul_sub, smul_smul, mul_div_cancel₀ _ four_pos.ne']

private theorem normalize_mix (S t : ℝ) (f : ℕ → V) (b : ℕ → ℝ) (s : List ℕ) :
    t • mix (scaledDiff S f) (s.map fun j => (j, b j)) =
      mix (diff (S / 4) f) (s.map fun j => (j, t * (b j * 4))) := by
  induction s with
  | nil => exact smul_zero _
  | cons j s ih =>
    rw [List.map_cons, mix, smul_add, ih, scaledDiff_eq, smul_smul, smul_smul,
      List.map_cons, mix, mul_assoc]

/-- Divide the sparse identity by 4d once, before the induction. -/
def scaledShift (X : E →ₗ[ℝ] E) (S a d : ℝ) (b : ℕ → ℝ)
    (hS : 0 < S) (ha : 0 ≤ a) (hd : 0 < d) (hb : ∀ j ∈ fourSupport, 0 ≤ b j)
    (he : ∀ x : E, d • scaledDiff S (fun i => (X^[i]) x) 24 =
      a • ((X^[2]) x) + mix (scaledDiff S (fun i => (X^[i]) x))
        (fourSupport.map fun j => (j, b j))) :
    Shift X 24 (S / 4) := by
  have ht := mul_pos hd four_pos
  have ht' := (inv_pos.mpr ht).le
  refine sparse24 X _ (div_nonneg hS.le four_pos.le) ((d * 4)⁻¹ * a)
    (fun j => (d * 4)⁻¹ * (b j * 4)) (mul_nonneg ht' ha)
    (fun j hj => mul_nonneg ht' (mul_nonneg (hb j hj) four_pos.le)) ?_
  intro x
  have eq := he x
  rw [scaledDiff_eq, smul_smul] at eq
  rw [← inv_smul_smul₀ ht.ne' (diff _ _ 24), eq, smul_add, smul_smul, normalize_mix]

/-- The panel of images is scaled by S^(n+1). -/
theorem scaled_P {X : E →ₗ[ℝ] E} {Q : E →ₗ[ℝ] V} {S : ℝ}
    (hX : ∀ x, X x = S • B x) (hQ : ∀ x, Q x = S • R x)
    (U : V →ₗ[ℝ] E) (n : ℕ) (v : V) :
    P X U Q n v = S ^ (n + 1) • P B U R n v := by
  have step (i : ℕ) : (X^[i]) (U v) = S ^ i • (B^[i]) (U v) := by
    induction i with
    | zero => rw [pow_zero, one_smul, Function.iterate_zero_apply, Function.iterate_zero_apply]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, hX, smul_smul, pow_succ,
        Function.iterate_succ_apply']
  rw [P, step, map_smul, hQ, smul_smul, pow_succ, P]

/-- Use the scaled shift together with exactly the two scaled panels. -/
theorem scaled_preserves {X : E →ₗ[ℝ] E} {Q : E →ₗ[ℝ] V} {S : ℝ}
    (hS : 0 < S) (hX : ∀ x, X x = S • B x) (hQ : ∀ x, Q x = S • R x)
    (h : Shift X 24 (S / 4)) (hQU : ∀ v, Q (U v) = 0)
    (hp : ∀ n, 1 ≤ n → n ≤ 69 → ∀ i, P X U Q n (r i) ∈ span r)
    (hy : ∀ n, 45 ≤ n → n ≤ 68 → ∀ i,
      scaledDiff S (fun j => P X U Q j (r i)) n ∈ span r) :
    ∀ (n : ℕ) (v : V), v ∈ span r → R ((B^[n]) (U v)) ∈ span r := by
  have all := preserves70 h hQU hp (by
    intro n hl hu i
    have hm := hy n hl hu i
    rw [scaledDiff_eq] at hm
    exact (span_cone r).unscale four_pos hm)
  intro n v hv
  have hm : P X U Q n v ∈ span r := all n v hv
  rw [scaled_P hX hQ] at hm
  exact (span_cone r).unscale (pow_pos hS _) hm

end HardCoreTransfer.ConeShift

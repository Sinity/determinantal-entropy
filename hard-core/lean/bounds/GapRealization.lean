import WindowLawDefs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Logic.Function.Iterate

/-!
# Realizing window weights from gap maps

For the range-two lower bound in Sinity, *How dense can a finitely dependent
hard-core process be?*, §§2, 7. A gap of length `n+1` has `n` internal
absences. We test the maps `R B^n U` directly.
-/

noncomputable section
namespace HardCoreTransfer.Gap

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]

/-- Linear data before imposing any invariant set. -/
structure Model (E V : Type*) [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℝ V] where
  r : E
  L : E →ₗ[ℝ] ℝ
  T : E →ₗ[ℝ] E
  U : V →ₗ[ℝ] E
  R : E →ₗ[ℝ] V
  e : V
  w : V →ₗ[ℝ] ℝ
  p : ℝ
  Tr : T r = r
  LT : ∀ x, L (T x) = L x
  Lr : L r = 1
  TT : ∀ x, T (T x) = L x • r
  RU : ∀ v, R (U v) = 0
  Rr : R r = e
  LU : ∀ v, L (U v) = p * w v
  we : w e = 1
  pos : 0 < p

/-- A mask acts on column vectors with its leftmost letter outermost. -/
def act (T H : E →ₗ[ℝ] E) : List (Option Bool) → (E →ₗ[ℝ] E)
  | [] => LinearMap.id
  | none :: a => T.comp (act T H a)
  | some true :: a => H.comp (act T H a)
  | some false :: a => (T - H).comp (act T H a)

def weight (r : E) (L : E →ₗ[ℝ] ℝ) (T H : E →ₗ[ℝ] E)
    (a : List (Option Bool)) : ℝ := L (act T H a r)

theorem act_append (T H : E →ₗ[ℝ] E) (a b : List (Option Bool)) (x : E) :
    act T H (a ++ b) x = act T H a (act T H b x) := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    match c with
    | none | some true | some false => simp only [List.cons_append, act, LinearMap.comp_apply, ih]

/-- Mask identities and positivity require no factorization of H. -/
theorem weight_windowLaw (r : E) (L : E →ₗ[ℝ] ℝ) (T H : E →ₗ[ℝ] E)
    (hLr : L r = 1) (hTr : T r = r) (hLT : ∀ x, L (T x) = L x)
    (hTT : ∀ x, T (T x) = L x • r) (hHH : ∀ x, H (H x) = 0)
    (G : Set E) (hr : r ∈ G) (ha : ∀ {x y}, x ∈ G → y ∈ G → x + y ∈ G)
    (hB : ∀ x ∈ G, (T - H) x ∈ G) (hH : ∀ x ∈ G, H x ∈ G)
    (hL : ∀ x ∈ G, 0 ≤ L x) : WindowLaw (weight r L T H) := by
  have hT (x) (hx : x ∈ G) : T x ∈ G := by
    simpa only [LinearMap.sub_apply, sub_add_cancel] using ha (hB x hx) (hH x hx)
  constructor
  · intro a
    apply hL
    induction a with
    | nil => exact hr
    | cons c a ih =>
      match c with
      | none => exact hT _ ih
      | some true => exact hH _ ih
      | some false => exact hB _ ih
  · exact hLr
  · intro a
    exact hLT _
  · intro a
    simp only [weight, act_append, act, LinearMap.comp_apply, LinearMap.id_apply, hTr]
  · intro a b
    simp only [weight, act_append, act, LinearMap.comp_apply, LinearMap.sub_apply,
      map_sub, sub_add_cancel]
  · change L (H (H r)) = 0
    rw [hHH, map_zero]
  · intro a b
    simp only [weight, act_append, act, LinearMap.comp_apply, hTT, map_smul,
      smul_eq_mul]
    exact mul_comm _ _

namespace Model
variable (m : Model E V)

def H := m.U.comp m.R
def B := m.T - m.H
def W := weight m.r m.L m.T m.H

/-- All present-site observations following arbitrarily many absences lie in K. -/
def G (K : Set V) : Set E := {x | ∀ n : ℕ, m.R ((m.B^[n]) x) ∈ K}


theorem HH (x : E) : m.H (m.H x) = 0 := by
  change m.U (m.R (m.U (m.R x))) = 0
  rw [m.RU, map_zero]

theorem density : m.W [some true] = m.p := by
  change m.L (m.U (m.R m.r)) = m.p
  rw [m.Rr, m.LU, m.we, mul_one]

theorem observe (x : E) : m.w (m.R (m.T (m.T x))) = m.L x := by
  rw [m.TT, map_smul, m.Rr, map_smul, m.we, smul_eq_mul, mul_one]

variable (K : Set V)

theorem zero_mem_G (h0 : (0 : V) ∈ K) : 0 ∈ m.G K := by
  intro n
  have hn : (m.B^[n]) 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
  rwa [hn, map_zero]

theorem add_mem_G (ha : ∀ {x y}, x ∈ K → y ∈ K → x + y ∈ K)
    {x y : E} (hx : x ∈ m.G K) (hy : y ∈ m.G K) : x + y ∈ m.G K := by
  intro n
  have hn : (m.B^[n]) (x + y) = (m.B^[n]) x + (m.B^[n]) y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
  rw [hn, map_add]
  exact ha (hx n) (hy n)

theorem smul_mem_G (hs : ∀ {a : ℝ} {x}, 0 ≤ a → x ∈ K → a • x ∈ K)
    {a : ℝ} {x : E} (ha : 0 ≤ a) (hx : x ∈ m.G K) : a • x ∈ m.G K := by
  intro n
  have hn : (m.B^[n]) (a • x) = a • (m.B^[n]) x := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_smul]
  rw [hn, map_smul]
  exact hs ha (hx n)

theorem B_mem_G (x : E) (hx : x ∈ m.G K) : m.B x ∈ m.G K :=
  fun n => hx (n + 1)

/-- The zero-length test follows from RU = 0. Only positive indices
are needed for the nontrivial part of the proof. -/
theorem windowLaw_pos (h0 : (0 : V) ∈ K)
    (ha : ∀ {x y}, x ∈ K → y ∈ K → x + y ∈ K)
    (hs : ∀ {a : ℝ} {x}, 0 ≤ a → x ∈ K → a • x ∈ K)
    (he : m.e ∈ K) (hw : ∀ v ∈ K, 0 ≤ m.w v)
    (hP : ∀ n : ℕ, 0 < n → ∀ v ∈ K, m.R ((m.B^[n]) (m.U v)) ∈ K) :
    WindowLaw m.W := by
  have hU (v) (hv : v ∈ K) : m.U v ∈ m.G K := by
    intro n
    cases n with
    | zero => change m.R (m.U v) ∈ K; rwa [m.RU]
    | succ n => exact hP _ (Nat.succ_pos n) v hv
  have hH (x) (hx : x ∈ m.G K) : m.H x ∈ m.G K := hU _ (hx 0)
  have hT (x) (hx : x ∈ m.G K) : m.T x ∈ m.G K := by
    simpa only [B, LinearMap.sub_apply, sub_add_cancel] using
      m.add_mem_G K ha (m.B_mem_G K x hx) (hH x hx)
  have hr : m.r ∈ m.G K := by
    have hp := hT _ (hT _ (hU _ he))
    rw [m.TT, m.LU, m.we, mul_one] at hp
    have h := m.smul_mem_G K hs (inv_nonneg.mpr m.pos.le) hp
    rwa [inv_smul_smul₀ m.pos.ne'] at h
  refine weight_windowLaw _ _ _ _ m.Lr m.Tr m.LT m.TT m.HH (m.G K) hr
    (m.add_mem_G K ha) (m.B_mem_G K) hH ?_
  intro x hx
  rw [← m.observe x]
  exact hw _ (hT _ (hT _ hx) 0)

theorem windowLaw (h0 : (0 : V) ∈ K)
    (ha : ∀ {x y}, x ∈ K → y ∈ K → x + y ∈ K)
    (hs : ∀ {a : ℝ} {x}, 0 ≤ a → x ∈ K → a • x ∈ K)
    (he : m.e ∈ K) (hw : ∀ v ∈ K, 0 ≤ m.w v)
    (hP : ∀ (n : ℕ) (v : V), v ∈ K → m.R ((m.B^[n]) (m.U v)) ∈ K) :
    WindowLaw m.W :=
  m.windowLaw_pos K h0 ha hs he hw fun n _ => hP n


/-- Write a point, then for each n write n absences and another point. -/
def gaps : List ℕ → List (Option Bool)
  | [] => [some true]
  | n :: ns => some true :: (List.replicate n (some false) ++ gaps ns)

/-- Exact endpoint-weight formula, in product order. -/
theorem weight_gaps (ns : List ℕ) :
    m.W (gaps ns) =
      m.p * m.w (ns.foldr (fun n v => m.R ((m.B^[n]) (m.U v))) m.e) := by
  have hb (n : ℕ) (x : E) :
      act m.T m.H (List.replicate n (some false)) x = (m.B^[n]) x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, Function.iterate_succ_apply']
      exact congrArg m.B ih
  have h : act m.T m.H (gaps ns) m.r =
      m.U (ns.foldr (fun n v => m.R ((m.B^[n]) (m.U v))) m.e) := by
    induction ns with
    | nil => exact congrArg m.U m.Rr
    | cons n ns ih =>
      change m.U (m.R (act m.T m.H (List.replicate n (some false) ++ gaps ns) m.r)) = _
      rw [act_append, ih, hb]
      rfl
  unfold W weight
  rw [h, m.LU]

/-- Basic gap identities, with index zero corresponding to distance one. -/
theorem BU (v : V) : m.B (m.U v) = m.T (m.U v) := by
  change m.T (m.U v) - m.U (m.R (m.U v)) = _
  rw [m.RU, map_zero, sub_zero]

theorem BBU (v : V) :
    m.B (m.B (m.U v)) = (m.p * m.w v) • m.r - m.U (m.R (m.T (m.U v))) := by
  rw [m.BU]
  change m.T (m.T (m.U v)) - m.U (m.R (m.T (m.U v))) = _
  rw [m.TT, m.LU]

theorem RBBU (v : V) : m.R (m.B (m.B (m.U v))) = (m.p * m.w v) • m.e := by
  rw [m.BBU, map_sub, map_smul, m.Rr, m.RU, sub_zero]

/-- Section 2's recurrence with A = RTU and Jv = p(wv)e. -/
theorem recurrence (n : ℕ) (v : V) :
    let F := fun (i : ℕ) (u : V) => m.R ((m.B^[i]) (m.U u))
    let a := m.R (m.T (m.U v))
    F (n + 3) v = F (n + 2) v - (F (n + 1) a - F n a) - F n ((m.p * m.w v) • m.e) := by
  intro F a
  have step : m.B (m.B (m.B (m.U v))) =
      m.B (m.B (m.U v)) - (m.B (m.U a) - m.U a) - m.U ((m.p * m.w v) • m.e) := by
    rw [m.BBU, map_sub]
    have hr : m.B ((m.p * m.w v) • m.r) =
        (m.p * m.w v) • m.r - m.U ((m.p * m.w v) • m.e) := by
      unfold B H
      rw [LinearMap.sub_apply, LinearMap.comp_apply, map_smul, m.Tr, map_smul, m.Rr]
    rw [hr]
    change _ - m.B (m.U a) = _ - m.U a - (m.B (m.U a) - m.U a) - _
    rw [sub_sub_sub_cancel_right, sub_right_comm]
  have sub (x y : E) : m.R ((m.B^[n]) (x - y)) =
      m.R ((m.B^[n]) x) - m.R ((m.B^[n]) y) := by
    have h : (m.B^[n]) (x - y) = (m.B^[n]) x - (m.B^[n]) y := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sub]
    rw [h, map_sub]
  change m.R ((m.B^[n]) (m.B (m.B (m.B (m.U v))))) = _
  rw [step, sub, sub, sub]
  rfl
end Model

namespace Triple

abbrev State (V : Type*) := ℝ × V × V

def L : State V →ₗ[ℝ] ℝ where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def T : State V →ₗ[ℝ] State V where
  toFun x := (x.1, 0, x.2.1)
  map_add' x y := by simp
  map_smul' c x := by simp

variable (p : ℝ) (e : V) (w : V →ₗ[ℝ] ℝ) (A : V →ₗ[ℝ] V)

def U : V →ₗ[ℝ] State V where
  toFun v := (p * w v, v, 0)
  map_add' x y := by simp [mul_add]
  map_smul' c x := by simp [smul_eq_mul, mul_left_comm p c]

def J : V →ₗ[ℝ] V where
  toFun v := (p * w v) • e
  map_add' x y := by simp [mul_add, add_smul]
  map_smul' c x := by simp [smul_eq_mul, smul_smul, mul_left_comm p c]

def R : State V →ₗ[ℝ] V where
  toFun x := x.1 • e - J p e w x.2.1 + (A - J p e w) x.2.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add]
    rw [add_sub_add_comm, add_add_add_comm]
  map_smul' c x := by simp [smul_add, smul_sub, smul_smul, smul_eq_mul]

/-- The state (s,a,b) uses one scalar and two copies of the gap space. -/
def model (hp : 0 < p) (he : w e = 1) : Model (State V) V where
  r := (1, 0, 0)
  L := L
  T := T
  U := U p w
  R := R p e w A
  e := e
  w := w
  p := p
  Tr := rfl
  LT _ := rfl
  Lr := rfl
  TT x := by change (x.1, (0 : V), (0 : V)) = x.1 • ((1 : ℝ), (0 : V), (0 : V)); simp
  RU v := by
    change (p * w v) • e - (p * w v) • e + (A - J p e w) 0 = 0
    rw [sub_self, map_zero, add_zero]
  Rr := by
    change (1 : ℝ) • e - J p e w 0 + (A - J p e w) 0 = e
    rw [one_smul, map_zero, map_zero, sub_zero, add_zero]
  LU _ := rfl
  we := he
  pos := hp

theorem RTU (v : V) : R p e w A (T (U p w v)) = A v := by
  change J p e w v - J p e w 0 + (A - J p e w) v = A v
  rw [map_zero, sub_zero, LinearMap.sub_apply, add_comm, sub_add_cancel]

theorem RTU_long (n : ℕ) (v : V) :
    R p e w A ((T^[n+2]) (U p w v)) = J p e w v := by
  have h : (T^[n+2]) (U p w v) = (p * w v, 0, 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl
  rw [h]
  change J p e w v - J p e w 0 + (A - J p e w) 0 = J p e w v
  rw [map_zero, map_zero, sub_zero, add_zero]

/-- Apply the cone criterion directly to the triple-state formulas. -/
theorem windowLaw (hp : 0 < p) (hwe : w e = 1) (K : Set V)
    (h0 : (0 : V) ∈ K) (ha : ∀ {x y}, x ∈ K → y ∈ K → x + y ∈ K)
    (hs : ∀ {a : ℝ} {x}, 0 ≤ a → x ∈ K → a • x ∈ K)
    (he : e ∈ K) (hw : ∀ v ∈ K, 0 ≤ w v)
    (hP : ∀ (n : ℕ) (v : V), v ∈ K →
      R p e w A ((((T (V := V)) - (U p w).comp (R p e w A))^[n]) (U p w v)) ∈ K) :
    WindowLaw (model p e w A hp hwe).W ∧ (model p e w A hp hwe).W [some true] = p :=
  ⟨(model p e w A hp hwe).windowLaw K h0 ha hs he hw hP, (model p e w A hp hwe).density⟩

end Triple
end HardCoreTransfer.Gap

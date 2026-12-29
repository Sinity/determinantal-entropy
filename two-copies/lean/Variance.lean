import Std

/-! Discrete-time witnesses for MathOverflow 58275. The scalar field can
be any linearly ordered field with the indicated Std instances. -/
namespace MO58275
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0]

inductive State where | A | B | C | D
  deriving DecidableEq
open State

abbrev Obs (K : Type) := State → K
abbrev Matrix (K : Type) := State → Obs K

def vec (a b c d : K) : Obs K
  | A => a | B => b | C => c | D => d

def avg (p f : Obs K) : K :=
  p A * f A + p B * f B + p C * f C + p D * f D

def step (P : Matrix K) (f : Obs K) (i : State) := avg (P i) f

def run (P : Matrix K) (f : Obs K) : Nat → Obs K
  | 0 => f
  | t+1 => step P (run P f t)

def prob (P : Matrix K) (n : Nat) (i j : State) :=
  run P (fun k => if k = j then 1 else 0) n i

def variance (P : Matrix K) (i : State) (f : Obs K) (t : Nat) :=
  run P (fun j => f j * f j) t i - run P f t i * run P f t i

def increasing (v : Nat → K) := ∀ m n, m ≤ n → v m ≤ v n

def stochastic (P : Matrix K) :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, avg (P i) (fun _ => 1) = 1

def irreducible (P : Matrix K) := ∀ i j, ∃ n : Nat, 0 < n ∧ 0 < prob P n i j

def aperiodic (P : Matrix K) :=
  ∀ i d, (∀ n : Nat, 0 < n → 0 < prob P n i i → d ∣ n) → d = 1

def equilibrium (P : Matrix K) (p : Obs K) :=
  (∀ i, 0 < p i) ∧ avg p (fun _ => 1) = 1 ∧
  (∀ j, avg p (fun i => P i j) = p j) ∧
  ∀ i j, p i * P i j = p j * P j i

def eigen (P : Matrix K) (f : Obs K) (r : K) := ∀ i, step P f i = r * f i

def four : Matrix K
  | A => vec (77/120) 0 (1/40) (1/3)
  | B => vec 0 (77/120) (1/40) (1/3)
  | C => vec (1/4) (1/4) (1/2) 0
  | D => vec (10/117) (10/117) 0 (97/117)

def pi : Obs K := vec (1/6) (1/6) (1/60) (13/20)
def score : Obs K := vec 1 (-1) 0 0

set_option maxHeartbeats 2000000

theorem chain : stochastic (four : Matrix K) ∧ (∀ i, (1/2 : K) ≤ four i i) ∧
    irreducible (four : Matrix K) ∧ aperiodic (four : Matrix K) ∧
    equilibrium four (pi : Obs K) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; cases i <;> cases j <;> simp only [four, vec] <;> grind
  · intro i; cases i <;> simp only [avg, four, vec] <;> grind
  · intro i; cases i <;> simp only [four, vec] <;> grind
  · intro i j
    refine ⟨2, by decide, ?_⟩
    cases i <;> cases j <;> simp [prob, run, step, avg, four, vec] <;> grind
  · intro i d h
    apply Nat.eq_one_of_dvd_one
    apply h 1 (by decide)
    cases i <;> simp [prob, run, step, avg, four, vec] <;> grind
  · intro i; cases i <;> simp only [pi, vec] <;> grind
  · simp only [pi, avg, vec]; grind
  · intro j; cases j <;> simp only [pi, avg, four, vec] <;> grind
  · intro i j; cases i <;> cases j <;> simp only [pi, four, vec] <;> grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem powers {P : Matrix K} {f : Obs K} {r : K} (h : eigen P f r)
    (t : Nat) (i : State) : run P f t i = r^t * f i := by
  induction t generalizing i with
  | zero => simp only [run]; grind
  | succ t ih =>
    have e := h i
    unfold step avg at e
    simp only [run, step, avg, ih]
    rw [Semiring.pow_succ]
    grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem constant_run {P : Matrix K} (h : stochastic P) (c : K) (t : Nat)
    (i : State) : run P (fun _ => c) t i = c := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have e := h.2 i
    unfold avg at e
    simp only [run, step, avg, ih]
    grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem deterministic {P : Matrix K} (h : stochastic P) (f : Obs K)
    (i : State) (t : Nat) :
    variance P i (fun _ => run P f t i) t = 0 := by
  simp only [variance, constant_run h]
  grind

theorem witness :
    eigen four score (77/120 : K) ∧ (0 : K) < 77/120 ∧ (77/120 : K) < 1 ∧
    score C = (0 : K) ∧ score A ≠ (score B : K) ∧
    avg pi score = (0 : K) ∧ avg pi (fun i => score i * score i) = (1/3 : K) ∧
    variance four C score 0 = (0 : K) ∧ variance four C score 1 = (1/2 : K) ∧
    variance four C score 2 = (137/240 : K) ∧
    variance four C score 3 = (590831/1123200 : K) ∧
    (1/3 : K) < variance four C score 3 ∧
    ¬ increasing (variance four C (score : Obs K)) ∧
    ¬ increasing (fun t => variance four C (run four (score : Obs K) t) t) := by
  have v2 : variance four C score 2 = (137/240 : K) := by
    simp only [variance, run, step, avg, four, vec, score]; grind
  have v3 : variance four C score 3 = (590831/1123200 : K) := by
    simp only [variance, run, step, avg, four, vec, score]; grind
  refine ⟨?_, by grind, by grind, rfl, ?_, ?_, ?_, ?_, ?_, v2, v3, ?_, ?_, ?_⟩
  · intro i; cases i <;> simp only [step, avg, four, vec, score] <;> grind
  · simp only [vec, score]; grind
  · simp only [avg, pi, vec, score]; grind
  · simp only [avg, pi, vec, score]; grind
  · simp only [variance, run, vec, score]; grind
  · simp only [variance, run, step, avg, four, vec, score]; grind
  · rw [v3]; grind
  · intro h
    have e := h 2 3 (by decide)
    rw [v2, v3] at e
    grind
  · intro h
    have e := h 1 2 (by decide)
    simp only [variance, run, step, avg, four, vec, score] at e
    grind

#print axioms chain
#print axioms powers
#print axioms deterministic
#print axioms witness

/-- The two differences from the mean of A and B transform by a 2×2 block. -/
private theorem block {r x y : K}
    (h : 3*(40*r-19)*x = -40*y)
    (k : 40*(117*r-58)*y = -117*x)
    (bad : r ≤ 0 ∨ 77/120 ≤ r) : x = 0 ∧ y = 0 := by
  have det : (40*r-19)*(117*r-58) ≠ 39 := by
    intro eq
    rcases bad with lo | hi
    · have hp : 0 ≤ -r := by grind
      have hh := OrderedRing.mul_nonneg hp hp
      grind
    · have hp : 0 ≤ 120*r-77 := by grind
      have hh := OrderedRing.mul_nonneg hp hp
      grind
  have z : ((40*r-19)*(117*r-58)-39)*x = 0 := by grind
  have hx : x = 0 := by grind
  exact ⟨hx, by grind⟩

/-- All other nonconstant eigenvectors have strictly smaller, positive
eigenvalue. At the top nonconstant eigenvalue there is just one line. -/
theorem principal {g : Obs K} {r : K} (h : eigen four g r)
    (nc : ∃ i j, g i ≠ g j) :
    (0 < r ∧ r < 77/120) ∨
    (r = 77/120 ∧ ∃ c : K, c ≠ 0 ∧ ∀ i, g i = c * score i) := by
  by_cases good : 0 < r ∧ r < 77/120
  · exact .inl good
  have a := h A
  have b := h B
  have c := h C
  have d := h D
  simp only [step, avg, four, vec] at a b c d
  obtain ⟨hx, hy⟩ := block (r := r) (x := g A + g B - 2*g C)
    (y := g A + g B - 2*g D) (by grind) (by grind) (by grind)
  have diff : g A ≠ g B := by
    intro eq
    obtain ⟨i,j,ne⟩ := nc
    cases i <;> cases j <;> grind
  have prod : (120*r-77)*(g A-g B) = 0 := by grind
  have root : r = 77/120 := by grind
  right
  refine ⟨root, g A, by grind, ?_⟩
  intro i
  cases i <;> simp only [score, vec] <;> grind

#print axioms principal

private theorem sq (x : K) : 0 ≤ x*x ∧ (x*x = 0 → x = 0) := by
  by_cases h : 0 ≤ x
  · exact ⟨OrderedRing.mul_nonneg h h, by grind⟩
  have hn : 0 ≤ -x := by grind
  have := OrderedRing.mul_nonneg hn hn
  grind

/-- Weighted quadratic form. Each edge contributes its conductance
times the square of the sum of its endpoint values. -/
theorem positive (g : Obs K) (nz : ∃ i, g i ≠ 0) :
    0 < avg pi (fun i => g i * step four g i) := by
  have ident : 720 * avg pi (fun i => g i * step four g i) =
      34*(g A*g A + g B*g B) + 308*(g D*g D) +
      3*((g A+g C)*(g A+g C) + (g B+g C)*(g B+g C)) +
      40*((g A+g D)*(g A+g D) + (g B+g D)*(g B+g D)) := by
    simp only [avg, step, pi, four, vec]
    grind
  have a := sq (g A)
  have b := sq (g B)
  have d := sq (g D)
  have ac := sq (g A+g C)
  have bc := sq (g B+g C)
  have ad := sq (g A+g D)
  have bd := sq (g B+g D)
  obtain ⟨i, hi⟩ := nz
  cases i <;> grind

#print axioms positive

/-- Closed existence statement over exact rationals. -/
theorem counterexample :
    ∃ (P : Matrix Rat) (p f : Obs Rat) (x : State) (r : Rat),
      stochastic P ∧ (∀ i, 1/2 ≤ P i i) ∧ irreducible P ∧ aperiodic P ∧
      equilibrium P p ∧ (∀ g : Obs Rat, (∃ i, g i ≠ 0) →
        0 < avg p (fun i => g i * step P g i)) ∧
      eigen P f r ∧ 0 < r ∧ r < 1 ∧ f x = 0 ∧ (∃ i j, f i ≠ f j) ∧
      (∀ g s, eigen P g s → (∃ i j, g i ≠ g j) →
        (0 < s ∧ s < r) ∨ (s = r ∧ ∃ c, c ≠ 0 ∧ ∀ i, g i = c * f i)) ∧
      ¬ increasing (variance P x f) := by
  obtain ⟨st, lazyP, irr, ap, eq⟩ := chain (K := Rat)
  obtain ⟨eig, lo, hi, zero, diff, _, _, _, _, _, _, _, fail, _⟩ := witness (K := Rat)
  exact ⟨four, pi, score, C, 77/120, st, lazyP, irr, ap, eq, positive,
    eig, lo, hi, zero, ⟨A,B,diff⟩, fun _ _ => principal, fail⟩

#print axioms counterexample

namespace Two

def P (i j : Bool) : K :=
  if i then (if j then 5/6 else 1/6) else 1/2
def mass (i : Bool) : K := if i then 3/4 else 1/4
def f (i : Bool) : K := if i then 1 else -3
def dot (p g : Bool → K) := p false * g false + p true * g true
def act (g : Bool → K) (i : Bool) := dot (P i) g
def iter (g : Bool → K) : Nat → Bool → K
  | 0 => g
  | t+1 => act (iter g t)
def V (t : Nat) : K :=
  iter (fun i => f i * f i) t false - iter f t false * iter f t false

/-- All entries are positive, so each ordered pair communicates in
one step and each return-time set contains one. -/
theorem chain :
    (∀ i j, (0 : K) < P i j) ∧ (∀ i, (1/2 : K) ≤ P i i) ∧
    (∀ i, dot (P i) (fun _ => 1) = (1 : K)) ∧
    (∀ i, (0 : K) < mass i) ∧ dot mass (fun _ => 1) = (1 : K) ∧
    (∀ j, dot mass (fun i => P i j) = (mass j : K)) ∧
    (∀ i j, mass i * P i j = (mass j * P j i : K)) ∧
    (∀ i, act f i = (1/3 : K) * f i) ∧ f false ≠ (f true : K) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; cases i <;> cases j <;> simp [P] <;> grind
  · intro i; cases i <;> simp [P] <;> grind
  · intro i; cases i <;> simp [P, dot] <;> grind
  · intro i; cases i <;> simp [mass] <;> grind
  · simp [mass, dot]; grind
  · intro j; cases j <;> simp [mass, dot, P] <;> grind
  · intro i j; cases i <;> cases j <;> simp [mass, P] <;> grind
  · intro i; cases i <;> simp [act, dot, P, f] <;> grind
  · simp [f]; grind

theorem drop :
    V 0 = (0 : K) ∧ V 1 = (4 : K) ∧ V 2 = (32/9 : K) ∧ V 3 = (260/81 : K) ∧
    dot mass f = (0 : K) ∧ dot mass (fun i => f i * f i) = (3 : K) ∧
    ¬ increasing (V : Nat → K) := by
  have v1 : V 1 = (4 : K) := by simp [V, iter, act, dot, P, f]; grind
  have v2 : V 2 = (32/9 : K) := by simp [V, iter, act, dot, P, f]; grind
  refine ⟨?_, v1, v2, ?_, ?_, ?_, ?_⟩
  · simp [V, iter, f] <;> grind
  · simp [V, iter, act, dot, P, f]; grind
  · simp [dot, mass, f]; grind
  · simp [dot, mass, f]; grind
  · intro h
    have e := h 1 2 (by decide)
    grind

#print axioms chain
#print axioms drop
end Two

namespace Cycle

inductive Site where | O | I | II | III | IV
  deriving DecidableEq
open Site

def row {α : Type} (a b c d e : α) : Site → α
  | O => a | I => b | II => c | III => d | IV => e

def rot := row I II III IV O

theorem orbit (i j : Site) :
    j = i ∨ j = rot i ∨ j = rot (rot i) ∨ j = rot (rot (rot i)) ∨
      j = rot (rot (rot (rot i))) := by
  cases i <;> cases j <;> decide

#print axioms orbit

def P : Site → Site → K
  | O => row (1/2) (1/4) 0 0 (1/4)
  | I => row (1/4) (1/2) (1/4) 0 0
  | II => row 0 (1/4) (1/2) (1/4) 0
  | III => row 0 0 (1/4) (1/2) (1/4)
  | IV => row (1/4) 0 0 (1/4) (1/2)

def f (s : K) := row 1 (-(1+s)/4) ((s-1)/4) ((s-1)/4) (-(1+s)/4)
def dot (p g : Site → K) :=
  p O*g O + p I*g I + p II*g II + p III*g III + p IV*g IV
def act (g : Site → K) (i : Site) := dot (P i) g
def iter (g : Site → K) : Nat → Site → K
  | 0 => g
  | t+1 => act (iter g t)
def V (s : K) (t : Nat) :=
  iter (fun i => f s i * f s i) t O - iter (f s) t O * iter (f s) t O

theorem chain :
    (∀ i j, (0 : K) ≤ P i j) ∧ (∀ i, P i i = (1/2 : K)) ∧
    (∀ i, dot (P i) (fun _ => 1) = (1 : K)) ∧
    (∀ i j, P i j = (P j i : K)) ∧
    (∀ i j, P (rot i) (rot j) = (P i j : K)) ∧
    (∀ i j, (0 : K) < iter (fun k => if k = j then 1 else 0) 2 i) ∧
    (∀ j, dot (fun _ => 1/5) (fun i => P i j) = (1/5 : K)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; cases i <;> cases j <;> simp only [P, row] <;> grind
  · intro i; cases i <;> rfl
  · intro i; cases i <;> simp only [dot, P, row] <;> grind
  · intro i j; cases i <;> cases j <;> rfl
  · intro i j; cases i <;> cases j <;> rfl
  · intro i j; cases i <;> cases j <;> simp [iter, act, dot, P, row] <;> grind
  · intro j; cases j <;> simp only [dot, P, row] <;> grind

theorem drop (s : K) (root : s*s = 5) (lo : 2 < s) (hi : s < 3) :
    (∀ i, act (f s) i = (3-s)/8 * f s i) ∧
    0 < (3-s)/8 ∧ (3-s)/8 < 1 ∧ f s O ≠ f s I ∧
    dot (fun _ => 1/5) (f s) = 0 ∧
    dot (fun _ => 1/5) (fun i => f s i * f s i) = 1/2 ∧
    V s 0 = 0 ∧ 1/2 < V s 1 ∧ V s 2 < V s 1 ∧ ¬ increasing (V s) := by
  have fall : V s 2 < V s 1 := by
    simp only [V, iter, act, dot, P, row, f]
    grind
  refine ⟨?_, by grind, by grind, ?_, ?_, ?_, ?_, ?_, fall, ?_⟩
  · intro i; cases i <;> simp only [act, dot, P, row, f] <;> grind
  · simp only [f, row]; grind
  · simp only [dot, f, row]; grind
  · simp only [dot, f, row]; grind
  · simp only [V, iter, f, row]; grind
  · simp only [V, iter, act, dot, P, row, f]; grind
  · intro h
    have := h 1 2 (by decide)
    grind

#print axioms chain
#print axioms drop
end Cycle

end MO58275

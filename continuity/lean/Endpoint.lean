import Std

namespace TiltPast

def mix (p x y : Rat) := (1-p)*x + p*y

theorem mix_le {p x y u v : Rat} (hp : 0 ≤ p) (hq : p ≤ 1)
    (hx : x ≤ u) (hy : y ≤ v) : mix p x y ≤ mix p u v := by
  have h := Rat.mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-p by grind)
  have k := Rat.mul_le_mul_of_nonneg_left hy hp
  unfold mix
  grind

def prob (b : Rat) (n j : Nat) := ((j:Rat)+b)/((n:Rat)+1)

theorem valid {b : Rat} (hb : 0 ≤ b) (hu : b ≤ 1) {n j : Nat} (h : j ≤ n) :
    0 ≤ prob b n j ∧ prob b n j ≤ 1 := by
  have hj : (j:Rat) ≤ n := Rat.natCast_le_natCast.mpr h
  have hn : (0:Rat) < n+1 := by grind
  have he : prob b n j * (n+1) = j+b := Rat.div_mul_cancel (by grind)
  constructor
  · apply Classical.byContradiction
    intro ht
    have := Rat.mul_lt_mul_of_pos_right (show prob b n j < 0 by grind) hn
    grind
  · apply Classical.byContradiction
    intro ht
    have := Rat.mul_lt_mul_of_pos_right (show 1 < prob b n j by grind) hn
    grind

def mean (b : Rat) : Nat → (Nat → Rat) → Rat
  | 0, f => f 0
  | n+1, f => mean b n (fun j => mix (prob b n j) (f j) (f (j+1)))

theorem transport {b K : Rat} (hb : 0 ≤ b) (hu : b ≤ 1) (n : Nat)
    (f g : Nat → Rat) (h : ∀ j, j ≤ n → f j ≤ g j + K) :
    mean b n f ≤ mean b n g + K := by
  induction n generalizing f g with
  | zero => exact h 0 (by decide)
  | succ n ih =>
    rw [mean, mean]
    apply ih
    intro j hj
    obtain ⟨hp,hq⟩ := valid hb hu hj
    have ht := mix_le hp hq (h j (by omega)) (h (j+1) (by omega))
    exact Rat.le_trans ht (by unfold mix; grind)

theorem coupled {b K : Rat} (hb : 0 ≤ b) (hu : b ≤ 1) (n : Nat)
    (f g : Nat → Rat) (h : ∀ j, j ≤ n →
      g j ≤ f j + K ∧ g (j+1) ≤ f j + K ∧ f j ≤ g j + K ∧ f j ≤ g (j+1) + K) :
    mean b (n+1) g ≤ mean b n f + K ∧ mean b n f ≤ mean b (n+1) g + K := by
  rw [mean]
  constructor
  · apply transport hb hu
    intro j hj
    obtain ⟨hp,hq⟩ := valid hb hu hj
    have ht := mix_le hp hq (h j hj).1 (h j hj).2.1
    exact Rat.le_trans ht (by unfold mix; grind)
  · apply transport hb hu
    intro j hj
    obtain ⟨hp,hq⟩ := valid hb hu hj
    have ht := mix_le hp hq (h j hj).2.2.1 (h j hj).2.2.2
    unfold mix at *
    grind

#print axioms coupled

def Near (K x y : Rat) := x ≤ y + K ∧ y ≤ x + K

theorem Near.scale {K x y a : Rat} (h : Near K x y) (ha : 0 ≤ a) :
    Near (a*K) (a*x) (a*y) := by
  have h₁ := Rat.mul_le_mul_of_nonneg_left h.1 ha
  have h₂ := Rat.mul_le_mul_of_nonneg_left h.2 ha
  unfold Near
  grind

theorem Near.unscale {K x y a : Rat} (h : Near (a*K) (a*x) (a*y)) (ha : 0 < a) :
    Near K x y := by
  unfold Near at *
  constructor
  · apply Classical.byContradiction
    intro ht
    have := Rat.mul_lt_mul_of_pos_right (show y + K < x by grind) ha
    grind
  · apply Classical.byContradiction
    intro ht
    have := Rat.mul_lt_mul_of_pos_right (show x + K < y by grind) ha
    grind

-- d is the first difference. k counts the steps after the first.
def total (d : Nat → Rat) (j : Nat) : Nat → Rat
  | 0 => d j
  | k+1 => total d j k + d (j+k+1)

def slope (d : Nat → Rat) (j k : Nat) := total d j k / ((k:Rat)+1)

theorem slope_id (d : Nat → Rat) (j k : Nat) :
    ((k:Rat)+1)*slope d j k = total d j k := by
  rw [Rat.mul_comm]
  exact Rat.div_mul_cancel (by grind)

theorem shift {d : Nat → Rat} {K : Rat} (hd : ∀ i, Near K (d i) (d (i+1)))
    (j k : Nat) : Near K (slope d j k) (slope d (j+1) k) := by
  apply Near.unscale (a := (k:Rat)+1) _ (by grind)
  rw [slope_id, slope_id]
  induction k with
  | zero => simpa [total,Rat.zero_add,Rat.one_mul] using hd j
  | succ k ih =>
    rw [total, total, show j+1+k+1 = j+k+1+1 by omega]
    have := hd (j+k+1)
    unfold Near at *
    grind

theorem divOne (x : Rat) : x / 1 = x := by
  simpa [Rat.mul_one] using (Rat.div_mul_cancel (a := x) (b := 1) (by decide))

theorem edge {d : Nat → Rat} {K : Rat} (hd : ∀ i, Near K (d i) (d (i+1)))
    (j k : Nat) : Near (((k:Rat)+1)*K) (slope d j k) (d (j+k+1)) := by
  induction k with
  | zero => simpa [slope,total,Rat.zero_add,Rat.one_mul,divOne] using hd j
  | succ k ih =>
    have h := ih.scale (show (0:Rat) ≤ k+1 by grind)
    rw [slope_id] at h
    have hh := (hd (j+k+1)).scale (show (0:Rat) ≤ (k:Rat)+1+1 by grind)
    apply Near.unscale (a := ((k+1:Nat):Rat)+1) _ (by grind)
    rw [slope_id, total, show j+(k+1)+1 = j+k+1+1 by omega]
    have hk := (hd 0)
    have hK : 0 ≤ K := by unfold Near at hk; grind
    have := Rat.mul_le_mul_of_nonneg_left hK (show (0:Rat) ≤ k+1 by grind)
    unfold Near at *
    grind

theorem extendRight {d : Nat → Rat} {K : Rat} (hd : ∀ i, Near K (d i) (d (i+1)))
    (j k : Nat) : Near K (slope d j k) (slope d j (k+1)) := by
  have h := edge hd j k
  have he := slope_id d j k
  apply Near.unscale (a := ((k+1:Nat):Rat)+1) _ (by grind)
  rw [slope_id d j (k+1), total]
  have hk := hd 0
  unfold Near at *
  grind

def secants (d : Nat → Rat) (n j : Nat) := slope d j (n-j)

def entry (b : Rat) (d : Nat → Rat) (n : Nat) := b * mean b n (secants d n)

theorem cancellation {b K : Rat} (hb : 0 ≤ b) (hu : b ≤ 1) {d : Nat → Rat}
    (hd : ∀ i, Near K (d i) (d (i+1))) (n : Nat) :
    Near (b*K) (entry b d (n+1)) (entry b d n) := by
  apply Near.scale _ hb
  apply coupled hb hu
  intro j hj
  unfold secants
  rw [show n+1-j = n-j+1 by omega, show n+1-(j+1) = n-j by omega]
  have h := shift hd j (n-j)
  have e := extendRight hd j (n-j)
  exact ⟨e.2,h.2,e.1,h.1⟩

def diff (φ : Nat → Rat) (i j : Nat) := φ (i+j+1) - φ (i+j)

theorem telescoping (φ : Nat → Rat) (i j k : Nat) :
    total (diff φ i) j k = φ (i+j+k+1) - φ (i+j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [total, ih]
    unfold diff
    grind

def extra (b : Rat) (d : Nat → Rat) : Nat → Rat
  | 0 => entry b d 0
  | n+1 => entry b d (n+1) - entry b d n

theorem extra_bound {b A K : Rat} (hb : 0 ≤ b) (hu : b ≤ 1) {φ : Nat → Rat}
    (ha : ∀ i, Near A (φ (i+1) - φ i) 0)
    (hk : ∀ i, Near K (φ (i+1) - φ i) (φ (i+2) - φ (i+1)))
    (i m : Nat) :
    Near (if m = 0 then b*A else b*K) (extra b (diff φ i) m) 0 := by
  cases m with
  | zero =>
    simpa [extra, entry, mean, secants, slope, total, diff, Rat.zero_add,
      divOne, Rat.mul_zero] using (ha i).scale hb
  | succ n =>
    have h := cancellation hb hu (d := diff φ i) (fun j => by
      simpa [diff,Nat.add_assoc] using hk (i+j)) n
    simp only [extra, Nat.succ_ne_zero, ↓reduceIte]
    unfold Near at *
    grind

#print axioms telescoping
#print axioms extra_bound

def sum : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n+1, f => sum n f + f n

def energy (n : Nat) (x : Nat → Rat) := sum n (fun i => x i * x i)

theorem sq (x : Rat) : 0 ≤ x*x := by
  rcases (show 0 ≤ x ∨ x ≤ 0 from Rat.le_total) with h|h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

theorem young {a z : Rat} (h : Near a z 0) (x y : Rat) :
    2*z*x*y ≤ a*(x*x+y*y) := by
  unfold Near at h
  have ha : 0 ≤ a := by grind
  rcases (show 0 ≤ x*y ∨ x*y ≤ 0 from Rat.le_total) with ht|ht
  · have := Rat.mul_le_mul_of_nonneg_right h.1 ht
    have := Rat.mul_nonneg ha (sq (x-y))
    grind
  · have := Rat.mul_le_mul_of_nonneg_right h.2 (show 0 ≤ -(x*y) by grind)
    have := Rat.mul_nonneg ha (sq (x+y))
    grind

theorem splitEnergy (n k : Nat) (x : Nat → Rat) :
    energy (k+n) x = energy k x + energy n (fun i => x (k+i)) := by
  unfold energy
  induction n with
  | zero => rw [Nat.add_zero, sum]; grind
  | succ n ih =>
    rw [Nat.add_succ, sum, ih, sum.eq_2 _ n]
    grind

theorem positiveEnergy (n : Nat) (x : Nat → Rat) : 0 ≤ energy n x := by
  unfold energy
  induction n with
  | zero => rw [sum]; grind
  | succ n ih => rw [sum]; have := sq (x n); grind

theorem subEnergy (n k M : Nat) (h : k+n ≤ M) (x : Nat → Rat) :
    energy n (fun i => x (k+i)) ≤ energy M x := by
  have e := splitEnergy (M-(k+n)) (k+n) x
  rw [show k+n+(M-(k+n)) = M by omega, splitEnergy n k] at e
  have := positiveEnergy k x
  have := positiveEnergy (M-(k+n)) (fun i => x (k+n+i))
  grind

def act (z : Nat → Nat → Rat) (x : Nat → Rat) (m i : Nat) :=
  sum m (fun j => z i j * x (j+1+i))

theorem step (z : Nat → Rat) {a : Rat} (h : ∀ i, Near a (z i) 0)
    (x y u : Nat → Rat) (c : Rat) (n : Nat) :
    sum n (fun i => 2*c*(u i + z i*x i)*y i) ≤
    sum n (fun i => 2*c*u i*y i) + a*(c*c*energy n x + energy n y) := by
  unfold energy
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih =>
    simp only [sum]
    have := young (h n) (c*x n) (y n)
    grind

theorem bilinear (z : Nat → Nat → Rat) (w : Nat → Rat)
    (h : ∀ i j, Near (w j) (z i j) 0) (x y : Nat → Rat) (c : Rat)
    (n m M : Nat) (hm : m+n ≤ M) :
    sum n (fun i => 2*c*act z x m i*y i) ≤
      sum m w * (c*c*energy M x + energy n y) := by
  induction m with
  | zero =>
    have hz : (fun i => 2*c*act z x 0 i*y i) = (fun _ => 0) := by
      funext i; unfold act; rw [sum]; grind
    rw [hz, sum]
    suffices sum n (fun _ => 0) = 0 by grind
    clear hm
    induction n with
    | zero => rfl
    | succ n ih => rw [sum,ih]; grind
  | succ m ih =>
    have h₀ := ih (by omega)
    have h₁ := step (fun i => z i m) (fun i => h i m)
      (fun i => x (m+1+i)) y (act z x m) c n
    have ha := h 0 m
    unfold Near at ha
    have h₂ := Rat.mul_le_mul_of_nonneg_left (subEnergy n (m+1) M hm x)
      (Rat.mul_nonneg (show 0 ≤ w m by grind) (sq c))
    rw [sum.eq_2 w m]
    exact Rat.le_trans h₁ (by grind)

theorem scaleSum (n : Nat) (c : Rat) (y : Nat → Rat) :
    sum n (fun i => 2*c*y i*y i) = 2*c*energy n y := by
  unfold energy
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum]; grind

def weight (b A K : Rat) (j : Nat) := if j = 0 then b*A else b*K

theorem mass (b A K : Rat) (m : Nat) :
    sum (m+1) (weight b A K) = b*(A+m*K) := by
  induction m with
  | zero => rw [sum, sum]; unfold weight; grind
  | succ m ih => rw [sum,ih]; unfold weight; grind

def output (φ : Nat → Rat) (b : Rat) (x : Nat → Rat) (m : Nat) :=
  act (fun i => extra b (diff φ i)) x (m+1)

theorem boundedBox {b A K : Rat} (hb : 0 ≤ b) (hu : b ≤ 1) {φ : Nat → Rat}
    (ha : ∀ i, Near A (φ (i+1) - φ i) 0)
    (hk : ∀ i, Near K (φ (i+1) - φ i) (φ (i+2) - φ (i+1)))
    (x : Nat → Rat) (n m : Nat) (hp : 0 < b*(A+m*K)) :
    energy n (output φ b x m) ≤ b*(A+m*K)*(b*(A+m*K))*energy (m+1+n) x := by
  let c := b*(A+m*K)
  let y := output φ b x m
  have t := bilinear (fun i => extra b (diff φ i)) (weight b A K)
    (extra_bound hb hu ha hk) x y c n (m+1) (m+1+n) (by omega)
  change sum n (fun i => 2*c*y i*y i) ≤ _ at t
  rw [scaleSum,mass] at t
  change 2*c*energy n y ≤ c*(c*c*energy (m+1+n) x + energy n y) at t
  change energy n y ≤ c*c*energy (m+1+n) x
  apply Classical.byContradiction
  intro ht
  have := Rat.mul_lt_mul_of_pos_right
    (show c*c*energy (m+1+n) x < energy n y by grind) (show 0 < c from hp)
  grind

#print axioms boundedBox

-- Coefficients of (1-z)^(-t), specified by the binomial recursion.
def coeff (t : Rat) : Nat → Rat
  | 0 => 1
  | k+1 => coeff t k * (k+t) / (k+1)

theorem recur (t : Rat) (k : Nat) :
    coeff t (k+1) * (k+1) = coeff t k * (k+t) := by
  rw [coeff]
  exact Rat.div_mul_cancel (by grind)

def term (b : Rat) (n : Nat) (f : Nat → Rat) (j : Nat) :=
  coeff b j * coeff (1-b) (n-j) * f j

def advance (b : Rat) (n : Nat) (f : Nat → Rat) (j : Nat) :=
  mix (prob b n j) (f j) (f (j+1))

theorem flow (b : Rat) (n : Nat) (f : Nat → Rat) (j : Nat) (h : j ≤ n) :
    (n+1 : Rat)*term b n (advance b n f) j =
    ((n:Rat)+1-j)*term b (n+1) f j + ((j:Rat)+1)*term b (n+1) f (j+1) := by
  have p : prob b n j * (n+1) = j+b := Rat.div_mul_cancel (by grind)
  have e : ((n-j:Nat):Rat) + j = n := by
    exact_mod_cast Nat.sub_add_cancel h
  have h₁ := recur b j
  have h₂ := recur (1-b) (n-j)
  unfold term advance mix
  rw [show n+1-j = n-j+1 by omega, show n+1-(j+1) = n-j by omega]
  grind

theorem prefixFlow (b : Rat) (n : Nat) (f : Nat → Rat) (k : Nat) (h : k ≤ n+1) :
    (n+1 : Rat)*sum k (term b n (advance b n f)) =
    (n+1 : Rat)*sum k (term b (n+1) f) + (k:Rat)*term b (n+1) f k := by
  induction k with
  | zero => simp only [sum]; grind
  | succ k ih =>
    have := ih (by omega)
    have := flow b n f k (by omega)
    simp only [sum]
    grind

theorem law (b : Rat) (n : Nat) (f : Nat → Rat) :
    mean b n f = sum (n+1) (term b n f) := by
  induction n generalizing f with
  | zero => simp [mean,sum,term,coeff,Rat.one_mul,Rat.zero_add]
  | succ n ih =>
    change mean b n (advance b n f) = _
    rw [ih, sum.eq_2 _ (n+1)]
    have e := prefixFlow b n f (n+1) (by omega)
    have hn : (n:Rat)+1 ≠ 0 := by grind
    have eq : sum (n+1) (term b n (advance b n f)) * (n+1) =
        (sum (n+1) (term b (n+1) f) + term b (n+1) f (n+1)) * (n+1) := by grind
    simpa only [Rat.mul_div_cancel hn] using congrArg (fun x : Rat => x / (n+1)) eq

#print axioms law

def prod (b t : Rat) (n j : Nat) := coeff b j * coeff t (n-j)

theorem convolution (b t : Rat) (n k : Nat) (h : k ≤ n+1) :
    ((n:Rat)+b+t)*sum k (prod b t n) =
    (n+1 : Rat)*sum k (prod b t (n+1)) + (k:Rat)*prod b t (n+1) k := by
  induction k with
  | zero => simp only [sum]; grind
  | succ k ih =>
    have e := ih (by omega)
    have hc : ((n-k:Nat):Rat) + k = n := by
      exact_mod_cast Nat.sub_add_cancel (show k ≤ n by omega)
    have h₁ := recur b k
    have h₂ := recur t (n-k)
    simp only [sum]
    unfold prod at *
    rw [show n+1-k = n-k+1 by omega, show n+1-(k+1) = n-k by omega] at *
    grind

theorem inverse (b : Rat) (n : Nat) : sum (n+2) (prod b (-b) (n+1)) = 0 := by
  induction n with
  | zero =>
    have := convolution b (-b) 0 1 (by decide)
    rw [sum.eq_2 _ 1]
    grind
  | succ n ih =>
    have e := convolution b (-b) (n+1) (n+2) (by omega)
    rw [ih] at e
    rw [sum.eq_2 _ (n+2)]
    have hn : (n:Rat)+2 ≠ 0 := by grind
    have eq : (sum (n+2) (prod b (-b) (n+2)) + prod b (-b) (n+2) (n+2))* (n+2) = 0 := by grind
    have hz : (0:Rat) / (n+2) = 0 := by simpa [Rat.zero_mul] using Rat.mul_div_cancel (a := 0) hn
    simpa only [Rat.mul_div_cancel hn, hz] using congrArg (fun x : Rat => x / (n+2)) eq

theorem lower (b : Rat) (k : Nat) :
    coeff (-b) (k+1) * (k+1) = -b * coeff (1-b) k := by
  induction k with
  | zero => rw [recur,coeff,coeff]; grind
  | succ k ih =>
    rw [recur]
    have := recur (1-b) k
    have hn : (k:Rat)+1 ≠ 0 := by grind
    have eq : coeff (-b) (k+1) * (((k+1:Nat):Rat) + -b) * (k+1) =
        -b * coeff (1-b) (k+1) * (k+1) := by grind
    simpa only [Rat.mul_div_cancel hn] using congrArg (fun x : Rat => x / (k+1)) eq

-- Lag n+1 in D^(-b) M D^b, where D = 1-S.
def raw (b : Rat) (φ : Nat → Rat) (i n : Nat) :=
  sum (n+2) (fun j => prod b (-b) (n+1) j * φ (i+j))

theorem center (b : Rat) (φ : Nat → Rat) (i n k : Nat) (h : k ≤ n+1) :
    sum k (fun j => prod b (-b) (n+1) j * φ (i+j)) =
    sum k (prod b (-b) (n+1)) * φ (i+n+1) +
    b * sum k (term b n (secants (diff φ i) n)) := by
  induction k with
  | zero => simp only [sum]; grind
  | succ k ih =>
    have e := ih (by omega)
    have s := slope_id (diff φ i) k (n-k)
    rw [telescoping, show i+k+(n-k) = i+n by omega] at s
    have l := lower b (n-k)
    simp only [sum]
    unfold prod term secants at *
    rw [show n+1-k = n-k+1 by omega]
    grind

theorem identify (b : Rat) (φ : Nat → Rat) (i n : Nat) :
    raw b φ i n = entry b (diff φ i) n := by
  have inv := inverse b n
  rw [sum.eq_2 _ (n+1)] at inv
  unfold raw entry
  rw [sum.eq_2 _ (n+1), center b φ i n (n+1) (by omega), law, Nat.add_succ i n]
  grind

#print axioms identify

-- Apply the off-diagonal conjugate to (1-S)x.
def LD (b : Rat) (φ x : Nat → Rat) (m i : Nat) :=
  sum (m+1) (fun j => raw b φ i j * (x (j+1+i) - x (j+2+i)))

theorem parts (b : Rat) (φ x : Nat → Rat) (m i : Nat) :
    LD b φ x m i = output φ b x m i - raw b φ i m * x (m+2+i) := by
  unfold LD output act
  induction m with
  | zero =>
    simp only [sum, extra, identify]
    grind
  | succ m ih =>
    simp only [sum.eq_2 _ (m+1)]
    rw [ih]
    simp only [extra, identify]
    grind

theorem endpoint {b A K : Rat} (hb : 0 ≤ b) (hu : b ≤ 1) {φ : Nat → Rat}
    (ha : ∀ i, Near A (φ (i+1) - φ i) 0)
    (hk : ∀ i, Near K (φ (i+1) - φ i) (φ (i+2) - φ (i+1)))
    (m : Nat) (hp : 0 < b*(A+m*K)) (x : Nat → Rat) (hx : ∀ j, m+2 ≤ j → x j = 0) :
    energy (m+2) (LD b φ x m) ≤ b*(A+m*K)*(b*(A+m*K))*energy (m+2) x := by
  have he : LD b φ x m = output φ b x m := by
    funext i
    rw [parts,hx _ (by omega)]
    grind
  have hz : ∀ k, energy (m+2+k) x = energy (m+2) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold energy at *
      rw [Nat.add_succ, sum, ih, hx _ (by omega)]
      grind
  have h := boundedBox hb hu ha hk x (m+2) m hp
  rw [Nat.add_comm (m+1) (m+2), hz] at h
  rw [he]
  exact h

#print axioms endpoint
end TiltPast

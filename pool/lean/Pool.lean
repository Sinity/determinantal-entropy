import Std
namespace Pool

def fall (m : Nat) : Nat → Nat
  | 0 => 1
  | s+1 => fall m s * (m-s)

def pairs : Nat → Nat
  | 0 => 0
  | s+1 => pairs s + s

theorem upper (m s : Nat) : fall m s ≤ m^s := by
  induction s with
  | zero => simp [fall]
  | succ s ih => rw [fall, Nat.pow_succ]; exact Nat.mul_le_mul ih (by omega)

theorem beyond (m s : Nat) (h : m < s) : fall m s = 0 := by
  cases s with
  | zero => omega
  | succ s => simp [fall, Nat.sub_eq_zero_of_le (show m ≤ s by omega)]

theorem twice (s : Nat) : 2 * pairs s = s * (s-1) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [pairs, Nat.mul_add, ih, Nat.add_sub_cancel]
    cases s <;> simp <;> grind

-- Cleared denominators, including size zero and sizes above capacity.
theorem collision (m s : Nat) :
    m * m^s ≤ m * fall m s + pairs s * m^s := by
  induction s with
  | zero => simp [fall, pairs]
  | succ s ih =>
    rw [fall, pairs, Nat.pow_succ]
    have h := Nat.mul_le_mul_left (m * fall m s)
      (show m ≤ m-s+s by omega)
    have k := Nat.mul_le_mul_right m ih
    have l := Nat.mul_le_mul_right (s*m) (upper m s)
    grind

#print axioms collision

def fac : Nat → Nat
  | 0 => 1
  | s+1 => (s+1)*fac s

theorem front (m s : Nat) : fall (m+1) (s+1) = (m+1)*fall m s := by
  induction s with
  | zero => simp [fall]
  | succ s ih => rw [fall, ih, Nat.succ_sub_succ_eq_sub, fall, Nat.mul_assoc]

theorem join (m s t : Nat) : fall m s * fall (m-s) t = fall m (s+t) := by
  induction t with
  | zero => simp [fall]
  | succ t ih => rw [fall, ← Nat.mul_assoc, ih, Nat.sub_sub, ← Nat.add_assoc, fall]

-- Enumerate chosen and unused positions together, preserving their order.
def splits {α : Type} : List α → Nat → List (List α × List α)
  | xs, 0 => [([],xs)]
  | [], _+1 => []
  | x::xs, k+1 =>
      (splits xs k).map (fun p => (x::p.1,p.2)) ++
      (splits xs (k+1)).map (fun p => (p.1,x::p.2))

variable {α : Type}
theorem count (xs : List α) (s : Nat) :
    (splits xs s).length * fac s = fall xs.length s := by
  induction xs generalizing s with
  | nil => cases s <;> simp [splits, fac, fall]
  | cons x xs ih =>
    cases s with
    | zero => simp [splits, fac, fall]
    | succ s =>
      simp only [splits, List.length_append, List.length_map, List.length_cons, front]
      rw [Nat.add_mul, ih (s+1), fac, Nat.mul_left_comm, ih s, fall]
      by_cases h : s ≤ xs.length
      · have e := congrArg (fun t => t * fall xs.length s) (Nat.sub_add_cancel h)
        grind
      · simp [beyond xs.length s (by omega)]

theorem sizes (xs : List α) (s : Nat) (p : List α × List α)
    (h : p ∈ splits xs s) : p.1.length = s ∧ p.2.length + s = xs.length := by
  induction xs generalizing s p with
  | nil => cases s <;> simp [splits] at h <;> simp [h]
  | cons x xs ih =>
    cases s with
    | zero => simp [splits] at h; simp [h]
    | succ s =>
      simp only [splits, List.mem_append, List.mem_map] at h
      rcases h with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩ <;>
        have := ih _ _ hu <;> simp only [List.length_cons] <;> omega
#print axioms count

def total {β : Type} (l : List β) (f : β → Nat) := (l.map f).sum

theorem constant {β : Type} (l : List β) (f : β → Nat) (c : Nat)
    (h : ∀ x ∈ l, f x = c) : total l f = l.length*c := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    rw [show total (x::l) f = f x + total l f by rfl, h x (by simp),
        ih (by grind), List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

-- f can be a common-denominator numerator of an integrated event weight.
theorem average (xs : List α) (s c : Nat) (f : List α → Nat)
    (h : ∀ ys, ys.length = s → f ys = c) :
    total (splits xs s) (fun p => f p.1) * fac s = fall xs.length s * c := by
  rw [constant _ _ c (fun p hp => h _ (sizes xs s p hp).1), ← count]
  grind

def blocks (xs : List α) (r a b : Nat) (f : List α → List α → List α → Nat) :=
  total (splits xs r) fun u =>
    total (splits u.2 a) fun v =>
      total (splits v.2 b) fun w => f u.1 v.1 w.1

theorem overlap (xs : List α) (r a b c : Nat) (f : List α → List α → List α → Nat)
    (h : ∀ i j k, i.length = r → j.length = a → k.length = b → f i j k = c) :
    blocks xs r a b f * fac r * fac a * fac b = fall xs.length (r+a+b) * c := by
  let n (m s : Nat) := (splits (List.range m) s).length
  have hn (ys : List α) (s : Nat) : (splits ys s).length = n ys.length s := by
    have pos (t : Nat) : 0 < fac t := by
      induction t with
      | zero => decide
      | succ t ih => exact Nat.mul_pos (by omega : 0 < t+1) ih
    apply Nat.eq_of_mul_eq_mul_right (pos s)
    simp only [n, count, List.length_range]
  unfold blocks
  rw [constant _ _ (n (xs.length-r) a * (n (xs.length-r-a) b * c))]
  · have eq (m s : Nat) : n m s * fac s = fall m s := by
      simp only [n, count, List.length_range]
    rw [← join, ← join, Nat.sub_add_eq, ← count xs r, ← eq _ a, ← eq _ b]
    grind
  · intro u hu
    obtain ⟨hi,hu'⟩ := sizes xs r u hu
    rw [constant _ _ (n (xs.length-r-a) b * c), hn, show u.2.length = xs.length-r by omega]
    intro v hv
    obtain ⟨hj,hv'⟩ := sizes u.2 a v hv
    rw [constant _ _ c (fun w hw => h _ _ _ hi hj (sizes v.2 b w hw).1),
        hn, show v.2.length = xs.length-r-a by omega]

#print axioms average
#print axioms overlap

theorem linear (l : List α) (f g : α → Nat) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [total, List.map_cons, List.sum_cons] at *; grind

theorem scale (l : List α) (c : Nat) (f : α → Nat) :
    total l (fun x => c * f x) = c * total l f := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [total, List.map_cons, List.sum_cons] at *; grind

-- Unnormalized product integral. Alphabet repetitions encode rational weights.
def iid (d : List α) : Nat → (List α → Nat) → Nat
  | 0, f => f []
  | m+1, f => total d fun x => iid d m (fun xs => f (x::xs))

theorem iidAdd (d : List α) (m : Nat) (f g : List α → Nat) :
    iid d m (fun xs => f xs + g xs) = iid d m f + iid d m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih => simp only [iid, ih, linear]

def sub (xs : List α) (s : Nat) (f : List α → Nat) :=
  total (splits xs s) fun p => f p.1

theorem subStep (x : α) (xs : List α) (s : Nat) (f : List α → Nat) :
    sub (x::xs) (s+1) f = sub xs s (fun ys => f (x::ys)) + sub xs (s+1) f := by
  simp [sub, total, splits, List.map_map, Function.comp_def]

theorem iidAverage (d : List α) (m s : Nat) (f : List α → Nat) :
    iid d m (fun xs => sub xs s f) =
    (splits (List.range m) s).length * d.length^(m-s) * iid d s f := by
  induction m generalizing s f with
  | zero => cases s <;> simp [iid, sub, splits, total]
  | succ m ih =>
    cases s with
    | zero =>
      rw [iid.eq_2]
      have eq : ∀ x : α, (fun xs => sub (x::xs) 0 f) = (fun xs => sub xs 0 f) := by
        intro x; funext xs; simp [sub, splits, total]
      simp only [eq]
      rw [constant d _ (iid d m (fun xs => sub xs 0 f)) (fun _ _ => rfl), ih]
      simp [splits, Nat.pow_succ, Nat.mul_comm, Nat.mul_assoc]
    | succ s =>
      rw [iid]
      simp only [subStep, iidAdd, ih, linear, scale]
      rw [constant d (fun _ => iid d (s+1) f) (iid d (s+1) f) (fun _ _ => rfl)]
      have pascal : (splits (List.range (m+1)) (s+1)).length =
          (splits (List.range m) s).length + (splits (List.range m) (s+1)).length := by
        have pos (t : Nat) : 0 < fac t := by
          induction t with
          | zero => decide
          | succ t ih => exact Nat.mul_pos (by omega : 0 < t+1) ih
        apply Nat.eq_of_mul_eq_mul_right (pos (s+1))
        have e := count (m::List.range m) (s+1)
        simp only [splits, List.length_append, List.length_map, List.length_cons,
          List.length_range] at e
        rw [count, List.length_range, e]
      rw [pascal, Nat.succ_sub_succ_eq_sub]
      by_cases h : s < m
      · have e : d.length^(m-s) = d.length^(m-(s+1))*d.length := by
          rw [← Nat.pow_succ]; congr 1; omega
        rw [e, iid]
        grind
      · have z : splits (List.range m) (s+1) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro p hp
          have := (sizes _ _ _ hp).2
          rw [List.length_range] at this
          omega
        simp [z, iid]
#print axioms iidAverage

theorem poolFactor (d : List α) (m s : Nat) (f : List α → Nat) :
    iid d m (fun xs => sub xs s f) * fac s * d.length^s =
    fall m s * d.length^m * iid d s f := by
  rw [iidAverage]
  have h := count (List.range m) s
  rw [List.length_range] at h
  by_cases hs : s ≤ m
  · have e : d.length^(m-s) * d.length^s = d.length^m := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hs]
    calc
      _ = ((splits (List.range m) s).length * fac s) *
          (d.length^(m-s) * d.length^s) * iid d s f := by grind
      _ = _ := by rw [h,e]
  · rw [beyond m s (by omega)] at h ⊢
    calc
      _ = ((splits (List.range m) s).length * fac s) *
          (d.length^(m-s) * d.length^s) * iid d s f := by grind
      _ = _ := by rw [h]; simp

#print axioms poolFactor

theorem tangent (u z d q : Nat) (hu : 0 < u) (norm : z*q = u*d) :
    2*u*d ≤ u*q + d*z := by
  have sq : 2*u*z ≤ u*u + z*z := by
    rcases Nat.le_total u z with h|h
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      grind
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      grind
  apply Nat.le_of_mul_le_mul_left _ hu
  have e := Nat.mul_le_mul_right q sq
  calc
    _ = 2*u*(z*q) := by rw [norm]; grind
    _ ≤ (u*u + z*z)*q := by rw [← Nat.mul_assoc]; exact e
    _ = u*(u*q) + z*(z*q) := by grind
    _ = _ := by rw [norm]; grind

theorem mono (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    total l f ≤ total l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x l ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (by grind))

-- t s and e s are scaled target and mean raw masses for a single event.
theorem deficit (m : Nat) (hm : 0 < m) (sizesL : List Nat) (t e : Nat → Nat)
    (law : ∀ s ∈ sizesL, m^s * e s = fall m s * t s) :
    m * total sizesL t ≤ m * total sizesL e + total sizesL (fun s => pairs s * t s) := by
  rw [← scale, ← scale sizesL m e, ← linear]
  apply mono
  intro s hs
  have h := Nat.mul_le_mul_right (t s) (collision m s)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hm (n := s))
  calc
    _ = m * m^s * t s := by grind
    _ ≤ _ := h
    _ = m * (m^s * e s) + m^s * (pairs s * t s) := by rw [law s hs]; grind
    _ = _ := by grind

theorem event (l : List α) (u m : Nat) (hu : 0 < u) (hm : 0 < m)
    (z d q : α → Nat) (ss : List Nat) (t e : Nat → Nat) (o : Nat)
    (norm : ∀ x ∈ l, z x * q x = u * d x)
    (law : ∀ s ∈ ss, m^s * e s = fall m s * t s)
    (raw : total ss e = total l d)
    (cross : total l (fun x => d x * z x) ≤ u * total l d + o) :
    m*u*total ss t ≤ m*u*total l q + u*total ss (fun s => pairs s * t s) + m*o := by
  have h := mono l _ _ (fun x hx => tangent u (z x) (d x) (q x) hu (norm x hx))
  rw [linear, scale, scale] at h
  have k := deficit m hm ss t e law
  rw [raw] at k
  have a : u * total l d ≤ u * total l q + o := by grind
  have b := Nat.mul_le_mul_left m a
  have c := Nat.mul_le_mul_left u k
  grind

#print axioms tangent
#print axioms deficit
#print axioms event

variable {β : Type}

theorem swap (l : List α) (j : List β) (f : α → β → Nat) :
    total l (fun x => total j (f x)) = total j (fun y => total l (fun x => f x y)) := by
  induction l with
  | nil => simp [total, List.map_const']
  | cons x l ih =>
    simp only [show ∀ g : α → Nat, total (x::l) g = g x + total l g from fun _ => rfl,
      linear, ih]

theorem rightScale (l : List α) (c : Nat) (f : α → Nat) :
    total l (fun x => f x * c) = total l f * c := by
  simp only [Nat.mul_comm _ c, scale]

def mix (l : List α) (f g : α → Nat) := total l fun x => f x * g x

def row (j : List β) (f : β → α → Nat) (x : α) := total j fun i => f i x

theorem aggregate (l : List α) (j : List β) (f : β → α → Nat) (g : α → Nat)
    (o : β → Nat)
    (h : ∀ i ∈ j, l.length * mix l (f i) g ≤ total l (f i) * total l g + l.length * o i) :
    l.length * mix l (row j f) g ≤ total l (row j f) * total l g + l.length * total j o := by
  have t := mono j _ _ h
  rw [linear, scale, rightScale, scale] at t
  unfold mix row at *
  simp only [← rightScale j]
  rw [swap l j, swap l j]
  exact t

theorem flipMix (l : List α) (f g : α → Nat) : mix l f g = mix l g f := by
  simp [mix, Nat.mul_comm]

theorem crossBound (l : List α) (j : List β) (u : Nat) (hl : 0 < l.length)
    (f g : β → α → Nat) (o : β → β → Nat)
    (mass : total l (row j g) ≤ l.length * u)
    (cell : ∀ i ∈ j, ∀ k ∈ j, l.length * mix l (f i) (g k) ≤
      total l (f i) * total l (g k) + l.length * o i k) :
    mix l (row j f) (row j g) ≤ u * total l (row j f) + total j (fun i => total j (o i)) := by
  have a := aggregate l j f (row j g) (fun i => total j (o i)) (by
    intro i hi
    rw [flipMix, Nat.mul_comm (total l (f i))]
    apply aggregate
    intro k hk
    rw [flipMix, Nat.mul_comm (total l (g k))]
    exact cell i hi k hk)
  apply Nat.le_of_mul_le_mul_left _ hl
  have b := Nat.mul_le_mul_left (total l (row j f)) mass
  grind

#print axioms crossBound

def charge (l : List α) (g : β → α → Nat) (hit : β → β → Bool) (i k : β) :=
  if hit i k then mix l (g i) (g k) else 0

-- hit marks intersecting pairs. The product identity is required only off hit.
theorem finitePool (l : List α) (j : List β) (u m : Nat)
    (hl : 0 < l.length) (hu : 0 < u) (hm : 0 < m)
    (f g : β → α → Nat) (q : α → Nat) (ss : List Nat) (t e : Nat → Nat)
    (hit : β → β → Bool)
    (dom : ∀ i ∈ j, ∀ x ∈ l, f i x ≤ g i x)
    (indep : ∀ i ∈ j, ∀ k ∈ j, hit i k = false →
      l.length * mix l (f i) (g k) = total l (f i) * total l (g k))
    (mass : total l (row j g) ≤ l.length * u)
    (norm : ∀ x ∈ l, row j g x * q x = u * row j f x)
    (law : ∀ s ∈ ss, m^s * e s = fall m s * t s)
    (raw : total ss e = total l (row j f)) :
    m*u*total ss t ≤ m*u*total l q + u*total ss (fun s => pairs s * t s) +
      m*total j (fun i => total j (charge l g hit i)) := by
  apply event l u m hu hm (row j g) (row j f) q ss t e _ norm law raw
  apply crossBound l j u hl f g _ mass
  intro i hi k hk
  unfold charge
  split
  · apply Nat.le_add_left_of_le
    exact Nat.mul_le_mul_left _ (mono l _ _ (fun x hx => Nat.mul_le_mul_right _ (dom i hi x hx)))
  · rename_i h
    rw [indep i hi k hk (by simp_all)]
    omega

theorem fallback (u z d q : Nat) (hu : 0 < u) (norm : z*q = u*d) (cap : q ≤ u) :
    d ≤ q + (z-u) ∧ q ≤ d + (u-z) := by
  have a := Nat.mul_le_mul_right (z-u) cap
  have b := Nat.mul_le_mul_right (u-z) cap
  have c := congrArg (fun t => t*q) (show z + (u-z) = u + (z-u) by omega)
  constructor <;> apply Nat.le_of_mul_le_mul_left _ hu <;> grind

#print axioms finitePool
#print axioms fallback
end Pool

namespace Pool
variable {α : Type}

-- Each position is unused (none) or belongs to exactly one of two sides.
def pick (side : Bool) : List (Option Bool) → List α → List α
  | [], _ => []
  | _::_, [] => []
  | a::as, x::xs =>
      if a = some side then x :: pick side as xs else pick side as xs

theorem unused (d : List α) (m : Nat) (f : List α → Nat) (h : List α → Nat)
    (e : ∀ x xs, f (x::xs) = h xs) :
    iid d (m+1) f = d.length * iid d m h := by
  rw [iid]
  exact constant _ _ _ (by intro x _; simp only [e])

theorem independent (d : List α) (mask : List (Option Bool)) (f g : List α → Nat) :
    d.length^mask.length * iid d mask.length
      (fun xs => f (pick true mask xs) * g (pick false mask xs)) =
    iid d mask.length (fun xs => f (pick true mask xs)) *
    iid d mask.length (fun xs => g (pick false mask xs)) := by
  induction mask generalizing f g with
  | nil => simp [iid]
  | cons a as ih =>
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (d.length^as.length)]
    simp only [iid.eq_2]
    cases a with
    | none =>
      simp only [pick, reduceCtorEq, ↓reduceIte]
      simp only [show ∀ c : Nat, total d (fun _ => c) = d.length*c from
        fun c => constant _ _ _ (fun _ _ => rfl)]
      have := ih f g
      grind
    | some b =>
      cases b
      · simp only [pick, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
        rw [constant d (fun _ => iid d as.length (fun xs => f (pick true as xs))) _
          (fun _ _ => rfl), Nat.mul_assoc, ← scale]
        have e (x : α) := ih f (fun ys => g (x::ys))
        simp only [e, scale]
        grind
      · simp only [pick, Option.some.injEq, Bool.true_eq_false, ↓reduceIte]
        rw [constant d (fun _ => iid d as.length (fun xs => g (pick false as xs))) _
          (fun _ _ => rfl), Nat.mul_assoc, ← scale]
        have e (x : α) := ih (fun ys => f (x::ys)) g
        simp only [e, rightScale]
        grind
#print axioms independent
end Pool

namespace Pool.Example
def pools := [(0,0),(0,1),(1,0),(1,1)]
def weight (i : Bool) (x : Nat × Nat) := if i then 2*x.1 else 2*x.2
def prob (x : Nat × Nat) := if x.1+x.2 = 0 then 0 else 2
def hit (i k : Bool) := i == k

-- Rank-one projection supported on half the space, E = nonempty.
theorem half : 32 ≤ 24 + 0 + 32 := by
  have h := finitePool pools [true,false] 2 2 (by decide) (by decide) (by decide)
    weight weight prob [1] (fun _ => 8) (fun _ => 8) hit
    (by intros; exact Nat.le_refl _)
    (by intro i _ k _; cases i <;> cases k <;> decide)
    (by decide)
    (by simp [pools]; decide)
    (by simp; decide)
    (by decide)
  exact h
#print axioms half
end Pool.Example

namespace Pool
variable {α : Type}

-- h a x is the marginal at shared tuple x including the 1/a! factor.
-- w a b includes the full multiplicity and sampling powers, on the
-- same unnormalized summation scale as the product of two h's.
theorem sharedSquare (l : List α) (j : List Nat) (m r : Nat) (hm : 0 < m)
    (h : Nat → α → Nat) (w : Nat → Nat → Nat)
    (shape : ∀ a ∈ j, ∀ b ∈ j,
      m^(r+a+b) * (fac r * m^r * w a b) = fall m (r+a+b) * mix l (h a) (h b)) :
    fac r * m^r * total j (fun a => total j (w a)) ≤
      total l (fun x => (row j h x)^2) := by
  have one (a : Nat) (ha : a ∈ j) (b : Nat) (hb : b ∈ j) :
      fac r * m^r * w a b ≤ mix l (h a) (h b) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hm (n := r+a+b))
    rw [shape a ha b hb]
    exact Nat.mul_le_mul_right _ (upper _ _)
  have both := mono j _ _ (fun a ha => mono j _ _ (one a ha))
  simp only [scale] at both
  apply Nat.le_trans both
  unfold mix
  simp only [swap j l, scale, rightScale, row, Nat.pow_two]
  exact Nat.le_refl _

#print axioms sharedSquare
#print axioms upper
#print axioms beyond
#print axioms twice
#print axioms sizes
#print axioms join
end Pool

import Entropy.Process
import Entropy.Subadditive

/-! Shannon entropy of finite marginals: strong subadditivity for an arbitrary binary process,
    then the rate of a stationary determinantal process by the subadditive theorem. -/
noncomputable section
namespace Entropy
open Finset Flip Filter Topology
open Matrix hiding row
open scoped ComplexOrder

section marginals
variable {V : Type} [DecidableEq V]

def cutTo {F G : Finset V} (h : F ⊆ G) (z : G → Bool) : F → Bool := fun i => z ⟨i.1, h i.2⟩

/-- Marginal laws of a binary process on V. -/
structure Family (p : ∀ F : Finset V, (F → Bool) → ℝ) : Prop where
  law : ∀ F, Law (p F)
  marg : ∀ (F G : Finset V) (h : F ⊆ G) (y : F → Bool),
    ∑ z : G → Bool with cutTo h z = y, p G z = p F y

variable {p : ∀ F : Finset V, (F → Bool) → ℝ} (hp : Family p)
include hp

lemma Family.expect {F G : Finset V} (h : F ⊆ G) (φ : (F → Bool) → ℝ) :
    ∑ z, p G z * φ (cutTo h z) = ∑ y, p F y * φ y := by
  rw [← sum_fiberwise (univ : Finset (G → Bool)) (cutTo h)]
  refine sum_congr rfl fun y _ => ?_
  rw [← hp.marg F G h y, sum_mul]
  exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]

lemma Family.le {F G : Finset V} (h : F ⊆ G) (z : G → Bool) : p G z ≤ p F (cutTo h z) := by
  rw [← hp.marg F G h]
  exact single_le_sum (f := p G) (fun _ _ => (hp.law G).nn _) (by simp)

lemma Family.ent {F G : Finset V} (h : F ⊆ G) :
    S (p F) = -∑ z, p G z * Real.log (p F (cutTo h z)) := by
  rw [hp.expect h fun y => Real.log (p F y), S, ← sum_neg_distrib]
  exact sum_congr rfl fun y _ => by rw [Real.negMulLog_eq_neg]

theorem Family.mono {F G : Finset V} (h : F ⊆ G) : S (p F) ≤ S (p G) := by
  rw [hp.ent h, hp.ent (Subset.refl G), neg_le_neg_iff]
  refine sum_le_sum fun z _ => ?_
  change p G z * Real.log (p G z) ≤ _
  rcases ((hp.law G).nn z).eq_or_lt with e | e
  · simp [← e]
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log e (hp.le h z)) e.le

/-- Extending a word on B to one more site and reading it on A and that site. -/
lemma Family.fibre {A B : Finset V} (hAB : A ⊆ B) {x : V} (hx : x ∉ B) (y : B → Bool) :
    ∑ z : ↥(insert x B) → Bool with cutTo (subset_insert x B) z = y,
      p (insert x A) (cutTo (insert_subset_insert x hAB) z) = p A (cutTo hAB y) := by
  rw [← hp.marg A (insert x A) (subset_insert x A)]
  refine sum_nbij' (fun z => cutTo (insert_subset_insert x hAB) z)
    (fun t i => if h : i.1 ∈ B then y ⟨i.1, h⟩ else t ⟨x, mem_insert_self x A⟩) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    obtain rfl := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  · intro t _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    funext i
    simp [cutTo, i.2]
  · intro z hz
    obtain rfl := (mem_filter.mp hz).2
    funext i
    by_cases h : i.1 ∈ B
    · simp [h, cutTo]
    · have : i.1 = x := (mem_insert.mp i.2).resolve_right h
      simp only [h, dite_false, cutTo]
      exact congrArg z (Subtype.ext this.symm)
  · intro t ht
    have ht := (mem_filter.mp ht).2
    funext i
    by_cases h : i.1 ∈ B
    · have hA : i.1 ∈ A := (mem_insert.mp i.2).resolve_left fun e => hx (e ▸ h)
      have := congrFun ht ⟨i.1, hA⟩
      simp only [cutTo] at this
      simp [h, cutTo, this]
    · have : i.1 = x := (mem_insert.mp i.2).resolve_right fun q => h (hAB q)
      simp only [h, dite_false, cutTo]
      exact congrArg t (Subtype.ext this.symm)
  · intro z _; rfl

/-- Strong subadditivity in increment form. -/
theorem Family.ssa {A B : Finset V} (hAB : A ⊆ B) {x : V} (hx : x ∉ B) :
    S (p (insert x B)) - S (p B) ≤ S (p (insert x A)) - S (p A) := by
  set U := insert x B
  have hB : B ⊆ U := subset_insert x B
  have hX : insert x A ⊆ U := insert_subset_insert x hAB
  have hA : A ⊆ U := hAB.trans hB
  have nn (F : Finset V) (y) := (hp.law F).nn y
  have total : ∑ z, p B (cutTo hB z) * p (insert x A) (cutTo hX z) / p A (cutTo hA z) ≤ 1 := by
    rw [← sum_fiberwise (univ : Finset (U → Bool)) (cutTo hB), ← (hp.law B).mass]
    refine sum_le_sum fun y _ => ?_
    have e : ∑ z : U → Bool with cutTo hB z = y,
        p B (cutTo hB z) * p (insert x A) (cutTo hX z) / p A (cutTo hA z) =
        p B y / p A (cutTo hAB y) *
          ∑ z : U → Bool with cutTo hB z = y, p (insert x A) (cutTo hX z) := by
      rw [mul_sum]
      refine sum_congr rfl fun z hz => ?_
      obtain rfl := (mem_filter.mp hz).2
      change _ / p A (cutTo hAB (cutTo hB z)) = _
      ring
    rw [e, hp.fibre hAB hx y]
    rcases eq_or_ne (p A (cutTo hAB y)) 0 with q | q
    · rw [q]; simpa using nn B y
    · rw [div_mul_cancel₀ _ q]
  have point (z : U → Bool) : p U z * Real.log (p B (cutTo hB z)) +
      p U z * Real.log (p (insert x A) (cutTo hX z)) - p U z * Real.log (p U z) -
      p U z * Real.log (p A (cutTo hA z)) ≤
      p B (cutTo hB z) * p (insert x A) (cutTo hX z) / p A (cutTo hA z) - p U z := by
    rcases (nn U z).eq_or_lt with e | e
    · rw [← e]; simp only [zero_mul, add_zero, sub_zero]
      exact div_nonneg (mul_nonneg (nn _ _) (nn _ _)) (nn _ _)
    · have b := e.trans_le (hp.le hB z)
      have c := e.trans_le (hp.le hX z)
      have a := e.trans_le (hp.le hA z)
      have t := Real.log_le_sub_one_of_pos (div_pos (mul_pos b c) (mul_pos a e))
      rw [Real.log_div (mul_pos b c).ne' (mul_pos a e).ne', Real.log_mul b.ne' c.ne',
        Real.log_mul a.ne' e.ne'] at t
      have t' := mul_le_mul_of_nonneg_left t e.le
      have r : p U z * (p B (cutTo hB z) * p (insert x A) (cutTo hX z) /
          (p A (cutTo hA z) * p U z) - 1) =
          p B (cutTo hB z) * p (insert x A) (cutTo hX z) / p A (cutTo hA z) - p U z := by
        field_simp
      rw [r] at t'
      linarith
  have s := sum_le_sum fun z (_ : z ∈ univ) => point z
  simp only [sum_add_distrib, sum_sub_distrib] at s
  rw [(hp.law U).mass] at s
  have hU : S (p U) = -∑ z, p U z * Real.log (p U z) := hp.ent (Subset.refl U)
  rw [hU, hp.ent hB, hp.ent hX, hp.ent hA]
  linarith

omit hp in
lemma shannon_range {ι : Type} [Fintype ι] [DecidableEq ι] {a : (ι → Bool) → ℝ} (h : Law a) :
    S a ∈ Set.Icc 0 (Fintype.card ι * Real.log 2) := by
  have := bitFlip_one h (d := 1/2) ⟨by norm_num, by norm_num⟩
  have e : S (bit (1/2)) = Real.log 2 := by
    have hb : ∀ b, bit (1/2) b = 1/2 := fun b => by cases b <;> norm_num [bit]
    unfold S
    rw [Fintype.sum_bool, hb, hb, Real.negMulLog, one_div, Real.log_inv]; ring
  rw [half_channel h, iidS ι (bitLaw ⟨by norm_num, by norm_num⟩), e] at this
  obtain ⟨l, u⟩ := this
  exact ⟨sub_le_self_iff _ |>.mp u, sub_nonneg.mp l⟩

end marginals

/-- Shannon entropy as a functional. -/
def shan : Func := fun _ _ _ p => S p

lemma shan_reindex {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (p : (ι → Bool) → ℝ) : S (fun y : κ → Bool => p fun i => y (e i)) = S p :=
  Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)).symm _ _ fun y => rfl

section stationary
variable {k : ℕ}
open Rate (Shift)

theorem toep_family {c : Shift k → ℂ} (hc : ∀ F, Contr (toep c F)) :
    Family fun F => mass (toep c F) where
  law F := (hc F).law
  marg F G h y := by
    have inj : Function.Injective fun i : F => (⟨i.1, h i.2⟩ : G) :=
      fun a b e => Subtype.ext (congrArg (fun z : G => z.1) e)
    exact marginal inj (toep c G) y

lemma ent_slide {G : Func} (g : ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) (p : (ι → Bool) → ℝ), G κ (fun y => p fun i => y (e i)) = G ι p)
    (c : Shift k → ℂ) (F : Finset (Shift k)) (u : Shift k) :
    ent G c (F.map (Equiv.addRight u).toEmbedding) = ent G c F := by
  let e : F ≃ (F.map (Equiv.addRight u).toEmbedding : Finset (Shift k)) :=
    F.equivMap (Equiv.addRight u).toEmbedding
  have : toep c F = (toep c (F.map (Equiv.addRight u).toEmbedding)).submatrix e e := by
    ext i j
    change c _ = c ((i.1 + u) - (j.1 + u))
    rw [add_sub_add_right_eq_sub]
  unfold ent
  rw [← g _ _ e (mass (toep c F)), this]
  congr 1
  funext y
  exact (mass_reindex e _ y).symm

/-- Entropy of finite sets of sites, with the lexicographic order on the lattice. -/
def lexEnt (c : Shift k → ℂ) (F : Finset (Lex (Fin k → ℤ))) : ℝ := ent shan c F

lemma lex_insert (c : Shift k → ℂ) (dec : DecidableEq (Lex (Fin k → ℤ)))
    (F : Finset (Lex (Fin k → ℤ))) (x : Lex (Fin k → ℤ)) :
    lexEnt c (@insert _ _ (@Finset.instInsert _ dec) x F) =
      ent shan c (@insert (Shift k) (Finset (Shift k)) _ x F) := by
  refine congrArg (ent shan c) ?_
  ext y
  exact (@mem_insert _ dec _ _ _).trans (mem_insert (α := Shift k)).symm

theorem toep_sub {c : Shift k → ℂ} (hc : ∀ F, Contr (toep c F)) :
    Sub (V := Lex (Fin k → ℤ)) (lexEnt c) (Real.log 2) := by
  have hp := toep_family hc
  have r (F : Finset (Shift k)) := shannon_range (hp.law F)
  refine ⟨?_, fun B x _ => ?_, fun A B x h hx => ?_, fun F u => ?_, fun x => ?_⟩
  · have := r ∅
    simp only [Fintype.card_coe, card_empty, Nat.cast_zero, zero_mul, Set.Icc_self,
      Set.mem_singleton_iff] at this
    exact this
  · rw [lex_insert]
    exact hp.mono (subset_insert (α := Shift k) x B)
  · rw [lex_insert, lex_insert]
    exact hp.ssa (V := Shift k) h hx
  · exact ent_slide (G := shan) (fun _ _ => shan_reindex) c F u
  · have q (x : Shift k) : ent shan c {x} ≤ Real.log 2 := by
      have := (r {x}).2
      rw [Fintype.card_coe, card_singleton, Nat.cast_one, one_mul] at this
      exact this
    exact q x

lemma Folner.ncard {F : ℕ → Finset (Shift k)} (fol : Folner F) (u : Shift k) :
    Tendsto (fun n => (Set.ncard {x | x ∈ F n ∧ x + u ∉ F n} : ℝ) / #(F n)) atTop (𝓝 0) := by
  refine (fol u).congr fun n => ?_
  rw [← Set.ncard_coe_finset, coe_filter]

/-- Shannon rate of a stationary determinantal law. -/
theorem shannon_limit {c : Shift k → ℂ} (hc : ∀ F, Contr (toep c F)) :
    ∃ L : ℝ, ∀ F : ℕ → Finset (Shift k), (∀ i, (F i).Nonempty) → Folner F →
      Tendsto (fun i => ent shan c (F i) / #(F i)) atTop (𝓝 L) :=
  ⟨_, fun F ne fol => (toep_sub hc).limit (Real.log_nonneg one_le_two) F ne fol.ncard⟩

end stationary
end Entropy

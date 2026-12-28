import Entropy.Cut

/-! What the limit argument uses about an entropy, and the proof for every finite Rényi order
    other than one and for min-entropy. -/
noncomputable section
namespace Entropy
open Finset Flip Filter Topology
open Matrix hiding row
open scoped ComplexOrder

abbrev Func := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ((ι → Bool) → ℝ) → ℝ

/-- Independent laws on the fibres of a map. -/
def glue {ι β : Type} [Fintype β] (b : ι → β)
    (p : ∀ c, ({i // b i = c} → Bool) → ℝ) (x : ι → Bool) : ℝ := ∏ c, p c fun i => x i

/-- Properties shared by all orders. -/
structure Basic (G : Func) : Prop where
  range : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : (ι → Bool) → ℝ), Law a →
    G ι a ∈ Set.Icc 0 (Fintype.card ι * Real.log 2)
  prod : ∀ (ι β : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] (b : ι → β)
    (p : ∀ c, ({i // b i = c} → Bool) → ℝ), (∀ c, Law (p c)) → G ι (glue b p) = ∑ c, G _ (p c)
  reindex : ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (p : (ι → Bool) → ℝ), G κ (fun y => p fun i => y (e i)) = G ι p

/-- Stability under noise and under bounded changes of log mass. -/
structure Good (G : Func) (n : ℝ → ℝ) (c : ℝ) : Prop extends Basic G where
  cost : 0 ≤ c
  small : Tendsto n (𝓝[>] 0) (𝓝 0)
  noise : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : (ι → Bool) → ℝ), Law a →
    ∀ d : ℝ, 0 < d → d < 1/2 → G ι (channel d a) - G ι a ∈ Set.Icc 0 (Fintype.card ι * n d)
  compare : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p r : (ι → Bool) → ℝ) (u : ℝ),
    (∀ x, 0 < p x) → (∀ x, 0 < r x) → (∀ x, |Real.log (p x) - Real.log (r x)| ≤ u) →
    |G ι p - G ι r| ≤ c * u

section words
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

def split (b : ι → β) : (ι → Bool) ≃ ∀ c, ({i // b i = c} → Bool) where
  toFun x c i := x i
  invFun y i := y (b i) ⟨i, rfl⟩
  left_inv x := rfl
  right_inv y := by
    funext c ⟨i, hi⟩
    subst hi; rfl

lemma glue_sum (b : ι → β) (p : ∀ c, ({i // b i = c} → Bool) → ℝ) :
    ∑ x, glue b p x = ∏ c, ∑ y, p c y := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (split b) _ _ fun x => rfl

lemma glue_law (b : ι → β) {p : ∀ c, ({i // b i = c} → Bool) → ℝ} (h : ∀ c, Law (p c)) :
    Law (glue b p) := by
  refine ⟨fun x => prod_nonneg fun c _ => (h c).nn _, ?_⟩
  rw [glue_sum]; exact prod_eq_one fun c _ => (h c).mass

lemma half_channel {a : (ι → Bool) → ℝ} (h : Law a) : channel (1/2) a = iid ι (bit (1/2)) := by
  have hb : ∀ b, bit (1/2) b = 1/2 := fun b => by cases b <;> norm_num [bit]
  funext x
  have hi : ∀ z : ι → Bool, iid ι (bit (1/2)) z = (1/2) ^ Fintype.card ι := fun z => by
    simp only [iid, hb, prod_const, card_univ]
  unfold channel mix
  simp only [hi, ← mul_sum]
  have : ∑ b : ι → Bool, a (toggle b x) = ∑ y, a y := by
    refine Fintype.sum_equiv (toggle x) _ _ fun b => congrArg a ?_
    funext i
    exact Bool.xor_comm _ _
  rw [this, h.mass, mul_one]

end words

/-! ### Finite orders -/
def ren (q : ℝ) : Func := fun _ _ _ p => H q p

lemma half_H {q : ℝ} (h1 : q ≠ 1) : H q (bit (1/2)) = Real.log 2 := by
  have hs : 1 - q ≠ 0 := sub_ne_zero.mpr h1.symm
  have e : Z q (bit (1/2)) = 2 ^ (1 - q) := by
    have : ∀ b, bit (1/2) b = 1/2 := fun b => by cases b <;> norm_num [bit]
    simp only [Z, this, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
    rw [Real.rpow_sub two_pos, Real.rpow_one, one_div, Real.inv_rpow two_pos.le]
    push_cast; ring
  rw [H, e, Real.log_rpow two_pos, mul_div_cancel_left₀ _ hs]

theorem ren_good {q : ℝ} (h0 : 0 < q) (h1 : q ≠ 1) :
    Good (ren q) (fun d => H q (bit d)) (q / |1 - q|) where
  cost := by positivity
  small := Rate.noise_zero h0
  range ι _ _ a h := by
    have := bitFlip h (d := 1/2) ⟨by norm_num, by norm_num⟩ h0 h1
    rw [half_channel h, iidH ι (bitLaw ⟨by norm_num, by norm_num⟩), half_H h1] at this
    obtain ⟨l, u⟩ := this
    exact ⟨sub_le_self_iff _ |>.mp u, sub_nonneg.mp l⟩
  prod ι β _ _ _ _ b p h := by
    have e : Z q (glue b p) = ∏ c, Z q (p c) := by
      unfold Z
      rw [← glue_sum b fun c y => p c y ^ q]
      exact sum_congr rfl fun x _ => (Real.finsetProd_rpow univ _ (fun c _ => (h c).nn _) q).symm
    unfold ren H
    rw [e, Real.log_prod fun c _ => ((h c).Zpos q).ne', sum_div]
  reindex ι κ _ _ _ _ e p := by
    have : Z q (fun y : κ → Bool => p fun i => y (e i)) = Z q p :=
      Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)).symm _ _ fun y => rfl
    simp only [ren, H, this]
  noise ι _ _ a h d hd hd' := bitFlip h ⟨hd.le, by linarith⟩ h0 h1
  compare ι _ _ p r u hp hr hu := Rate.atom_compare h0 hp hr hu

/-! ### Order infinity -/
def mini : Func := fun _ _ _ p => minH p

lemma bit_peak {d : ℝ} (hd : d ≤ 1/2) : minH (bit d) = -Real.log (1 - d) := by
  have h : peak (bit d) = 1 - d := by
    apply le_antisymm
    · obtain ⟨x, hx⟩ := attains (bit d)
      rw [hx]
      cases x
      · exact le_rfl
      · change d ≤ 1 - d; linarith
    · exact le_peak (bit d) false
  rw [minH, h]

lemma peak_glue {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] (b : ι → β)
    {p : ∀ c, ({i // b i = c} → Bool) → ℝ} (h : ∀ c, Law (p c)) :
    peak (glue b p) = ∏ c, peak (p c) := by
  apply le_antisymm
  · obtain ⟨x, hx⟩ := attains (glue b p)
    rw [hx]
    exact prod_le_prod₀ (fun c _ => (h c).nn _) fun c _ => le_peak _ _
  · choose y hy using fun c => attains (p c)
    have := le_peak (glue b p) ((split b).symm y)
    refine le_trans (le_of_eq (prod_congr rfl fun c _ => ?_)) this
    rw [hy]
    exact congrArg (p c) (congrFun ((split b).apply_symm_apply y) c).symm

private lemma peak_log {α : Type*} [Fintype α] [Nonempty α] {p r : α → ℝ} {u : ℝ}
    (hr : ∀ x, 0 < r x) (hu : ∀ x, Real.log (p x) - Real.log (r x) ≤ u) :
    Real.log (peak p) - Real.log (peak r) ≤ u := by
  obtain ⟨x, hx⟩ := attains p
  rw [hx]
  exact (sub_le_sub_left (Real.log_le_log (hr x) (le_peak r x)) _).trans (hu x)

theorem mini_good : Good mini (fun d => -Real.log (1 - d)) 1 where
  cost := zero_le_one
  small := by
    have ht : Tendsto (fun d : ℝ => 1 - d) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0)))
    simpa using (ht.log one_ne_zero).neg
  range ι _ _ a h := by
    have := bitFlip_inf h (d := 1/2) ⟨by norm_num, by norm_num⟩
    have e : -Real.log (1 - 1/2) = Real.log 2 := by
      rw [show (1:ℝ) - 1/2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
    rw [half_channel h, iidMinH ι (bitLaw ⟨by norm_num, by norm_num⟩), bit_peak le_rfl, e] at this
    obtain ⟨l, u⟩ := this
    exact ⟨sub_le_self_iff _ |>.mp u, sub_nonneg.mp l⟩
  prod ι β _ _ _ _ b p h := by
    unfold mini minH
    rw [peak_glue b h, Real.log_prod fun c _ => (peak_pos (h c)).ne', sum_neg_distrib]
  reindex ι κ _ _ _ _ e p := by
    have : peak (fun y : κ → Bool => p fun i => y (e i)) = peak p := by
      apply le_antisymm
      · obtain ⟨x, hx⟩ := attains fun y : κ → Bool => p fun i => y (e i)
        rw [hx]; exact le_peak p _
      · obtain ⟨x, hx⟩ := attains p
        rw [hx]
        simpa using le_peak (fun y : κ → Bool => p fun i => y (e i)) fun k => x (e.symm k)
    simp only [mini, minH, this]
  noise ι _ _ a h d hd hd' := by
    have := bitFlip_inf h (d := d) ⟨hd.le, by linarith⟩
    rwa [bit_peak hd'.le] at this
  compare ι _ _ p r u hp hr hu := by
    have a := peak_log hr fun x => (abs_le.mp (hu x)).2
    have b := peak_log (p := r) hp (u := u) fun x => by linarith [(abs_le.mp (hu x)).1]
    unfold mini minH
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Determinantal laws -/
section det
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

lemma pattern_det {K : Matrix ι ι ℂ} (h : K.IsHermitian) (x : ι → Bool) :
    (pattern K x).det = (mass K x : ℂ) :=
  Complex.ext rfl (by simp [pattern_real h])

lemma Contr.sub {κ : Type} [Fintype κ] [DecidableEq κ] {K : Matrix ι ι ℂ} (h : Contr K)
    {e : κ → ι} (he : Function.Injective e) : Contr (K.submatrix e e) := by
  refine ⟨h.pos.submatrix e, ?_⟩
  have := h.co.submatrix e
  have e' : (1 - K).submatrix e e = 1 - K.submatrix e e := by
    rw [← submatrix_one e he]; rfl
  rwa [e'] at this

/-- The block kernel gives independent blocks. -/
theorem blocked_mass (b : ι → β) {K : Matrix ι ι ℂ} (h : K.IsHermitian) :
    mass (blocked b K) = glue b fun c => mass (K.submatrix
      (Subtype.val : {i // b i = c} → ι) Subtype.val) := by
  funext x
  letI : LinearOrder β := LinearOrder.lift' (Fintype.equivFin β) (Fintype.equivFin β).injective
  have hb : (pattern (blocked b K) x).BlockTriangular b := by
    intro i j hij
    have hne : b i ≠ b j := (ne_of_lt hij).symm
    have hne' : i ≠ j := fun e => hne (congrArg b e)
    change row _ i (x i) j = 0
    cases x i <;> simp [row, blocked, hne, hne']
  have e (c : β) : ((pattern (blocked b K) x).toSquareBlock b c).det =
      (mass (K.submatrix (Subtype.val : {i // b i = c} → ι) Subtype.val) fun i => x i : ℂ) := by
    rw [← pattern_det (h.submatrix _)]
    congr 1
    ext ⟨i, hi⟩ ⟨j, hj⟩
    change row _ i (x i) j = row _ (⟨i, hi⟩ : {i // b i = c}) (x i) ⟨j, hj⟩
    cases x i <;> simp [row, blocked, hi, hj, Matrix.one_apply, Subtype.ext_iff]
  have hd := hb.det_fintype
  simp only [e, ← Complex.ofReal_prod] at hd
  exact congrArg Complex.re hd

theorem Good.cut {G : Func} {n : ℝ → ℝ} {c : ℝ} (g : Good G n c) (b : ι → β) {K : Matrix ι ι ℂ}
    (h : Contr K) {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) :
    |G ι (mass K) - G ι (mass (blocked b K))| ≤ Fintype.card ι * n d +
      c * ((1-2*d)^2 / (2*d^2) * ∑ i, ∑ j, ‖K i j - blocked b K i j‖ ^ 2) := by
  have l := g.noise ι _ h.law d hd hd'
  have r := g.noise ι _ (h.blocked b).law d hd hd'
  rw [← mass_noise] at l r
  have m := abs_le.mp (g.compare ι _ _ _ (h.mass_pos hd hd'.le) ((h.blocked b).mass_pos hd hd'.le)
    (h.cut b hd hd'.le))
  exact abs_le.mpr ⟨by linarith [l.1, l.2, r.1, r.2, m.1], by linarith [l.1, l.2, r.1, r.2, m.2]⟩

lemma mass_reindex {κ : Type} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (K : Matrix κ κ ℂ)
    (y : κ → Bool) : mass (K.submatrix e e) (fun i => y (e i)) = mass K y := by
  unfold mass
  congr 1
  rw [← det_submatrix_equiv_self e (pattern K y)]
  congr 1
  ext i j
  change row _ i (y (e i)) j = row K (e i) (y (e i)) (e j)
  cases y (e i) <;> simp [row, Matrix.one_apply]

end det
end Entropy

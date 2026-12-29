-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Bandwidth.Information
import Bandwidth.Process

/-! # Stage 1: the upper bounds in (1) -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Bandwidth
open Finset Matrix MeasureTheory
open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Observing farther sites lowers every average of a perspective function. -/
lemma near_mono {g : ℝ → ℝ → ℝ} (hg : Persp g) {n a w : ℕ} (haw : a ≤ w) (hw : w ≤ n)
    {K : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜} (hK : Contr K) :
    Obs g K (near hw) (Sum.inr ()) ≤ Obs g K (near (haw.trans hw)) (Sum.inr ()) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le haw
  let f' : Fin c → Fin n ⊕ Unit := fun j => near hw (Fin.natAdd a j)
  have e : near hw ∘ finSumFinEquiv = Sum.elim (near (haw.trans hw)) f' := by
    ext1 (i | i)
    · change near hw (finSumFinEquiv (Sum.inl i)) = _
      rw [finSumFinEquiv_apply_left]
      rfl
    · change near hw (finSumFinEquiv (Sum.inr i)) = _
      rw [finSumFinEquiv_apply_right]
      rfl
  rw [← obs_equiv g K finSumFinEquiv (near hw), e]
  refine obs_mono hg hK ?_
  have : site (Sum.elim (near (haw.trans hw)) f') (Sum.inr ()) =
      site (near hw) (Sum.inr ()) ∘ finSumFinEquiv.sumCongr (Equiv.refl Unit) := by
    rw [← e]; ext1 (i | i) <;> rfl
  rw [this]
  exact (near_inj hw).comp (Equiv.injective _)

/-- Entries vanish beyond distance b, and the target sees only the nearest b sites. -/
structure Banded (b : ℕ) {n : ℕ} (K : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜) : Prop where
  far : ∀ i j : Fin n, (i : ℕ) + b < j ∨ (j : ℕ) + b < i → K (Sum.inl i) (Sum.inl j) = 0
  col : ∀ i : Fin n, b ≤ i → K (Sum.inl i) (Sum.inr ()) = 0
  row : ∀ i : Fin n, b ≤ i → K (Sum.inr ()) (Sum.inl i) = 0

lemma first_inl {b n : ℕ} (i : Fin b) : first b n (Sum.inl i) = Sum.inl (Fin.castAdd n i) := rfl
lemma first_mid {b n : ℕ} (i : Fin n) :
    first b n (Sum.inr (Sum.inl i)) = Sum.inl (Fin.natAdd b i) := rfl
lemma first_inr {b n : ℕ} : first b n (Sum.inr (Sum.inr ())) = Sum.inr () := rfl

/-- After the nearest b sites are read, the next b sites take their place. -/
lemma Banded.read {b n : ℕ} {K : Matrix (Fin (b + n) ⊕ Unit) (Fin (b + n) ⊕ Unit) 𝕜}
    (h : Banded b K) (s : Fin b → Bool) :
    Banded b (schur (K.submatrix (first b n) (first b n)) s) := by
  set M := K.submatrix (first b n) (first b n)
  set N := (M.toBlocks₁₁ - zeros s)⁻¹
  have c1 (i : Fin n) (hi : b ≤ i) (q : Fin b) : M (Sum.inr (Sum.inl i)) (Sum.inl q) = 0 :=
    h.far _ _ (Or.inr (by simp; omega))
  have c2 (i : Fin n) (hi : b ≤ i) (q : Fin b) : M (Sum.inl q) (Sum.inr (Sum.inl i)) = 0 :=
    h.far _ _ (Or.inl (by simp; omega))
  have e (x y : Fin n ⊕ Unit) : schur M s x y = M (Sum.inr x) (Sum.inr y) -
      ∑ q', (∑ q, M (Sum.inr x) (Sum.inl q) * N q q') * M (Sum.inl q') (Sum.inr y) := by
    simp only [schur, Matrix.sub_apply, Matrix.mul_apply]
    rfl
  have z1 (i : Fin n) (hi : b ≤ i) (y : Fin n ⊕ Unit) :
      schur M s (Sum.inl i) y = M (Sum.inr (Sum.inl i)) (Sum.inr y) := by
    rw [e]; simp [c1 i hi]
  have z2 (i : Fin n) (hi : b ≤ i) (x : Fin n ⊕ Unit) :
      schur M s x (Sum.inl i) = M (Sum.inr x) (Sum.inr (Sum.inl i)) := by
    rw [e]; simp [c2 i hi]
  refine ⟨fun i j hij => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have q : M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = 0 :=
      h.far (Fin.natAdd b i) (Fin.natAdd b j) (by simp only [Fin.val_natAdd]; omega)
    rcases hij with r | r
    · rw [z2 j (by omega), q]
    · rw [z1 i (by omega), q]
  · rw [z1 i hi]
    exact h.col _ (by simp)
  · rw [z2 i hi]
    exact h.row _ (by simp)

/-- Display (3) on the line, for t layers of width b. -/
theorem decay {b : ℕ} (hb : 1 ≤ b) (t : ℕ) : ∀ (w n : ℕ) (_ : w = t * b) (hw : w ≤ n)
    (K : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜) (r : ℝ), Contr K → Banded b K →
    Cost K.toBlocks₁₁ (fun i => K (Sum.inl i) (Sum.inr ())) r →
    Obs eta K (near hw) (Sum.inr ()) - Obs eta K (near le_rfl) (Sum.inr ()) ≤
      2 * (ρ b ^ t * r) := by
  induction t with
  | zero =>
    intro w n e hw K r hK _ hr
    obtain rfl : w = 0 := by simpa using e
    rw [obs_empty, pow_zero, one_mul]
    exact (information_le hK).trans (mul_le_mul_of_nonneg_left
      (hr.nrm_le (hK.sub Sum.inl_injective)) (by norm_num))
  | succ t ih =>
    intro w n e hw K r hK hB hr
    obtain ⟨w', rfl⟩ : ∃ w', w = b + w' := ⟨t * b, by rw [e]; ring⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = b + n' := ⟨n - b, by omega⟩
    have e' : w' = t * b := by rw [Nat.succ_mul] at e; omega
    have hw' : w' ≤ n' := by omega
    set M := K.submatrix (first b n') (first b n') with hM
    have cM : Contr M := hK.sub (first b n').injective
    let H : Matrix (Fin b ⊕ Fin n') (Fin b ⊕ Fin n') 𝕜 :=
      K.toBlocks₁₁.submatrix finSumFinEquiv finSumFinEquiv
    let x : Fin b ⊕ Fin n' → 𝕜 := fun i => K (Sum.inl (finSumFinEquiv i)) (Sum.inr ())
    have cH : Contr H := (hK.sub Sum.inl_injective).sub finSumFinEquiv.injective
    have cx : Cost H x r := by
      obtain ⟨u, v, a, c, ha, hc, hac, q, hu, hv⟩ := hr
      refine ⟨u ∘ finSumFinEquiv, v ∘ finSumFinEquiv, a, c, ha, hc, hac, ?_, border_sub hu _, ?_⟩
      · ext i; exact congrFun q (finSumFinEquiv i)
      · have := border_sub hv finSumFinEquiv
        rwa [submatrix_sub, Pi.sub_apply, Pi.sub_apply, submatrix_one_equiv] at this
    have x0 (d : Fin n') : x (Sum.inr d) = 0 := hB.col _ (by simp)
    obtain ⟨r', h1, h2⟩ := layer cH (by simpa using hb) x0 cx
    have m1 : M.toBlocks₁₁ = H.toBlocks₁₁ := rfl
    have hM1 (s : Fin b → Bool) : (schur M s).toBlocks₁₁ = schur H s := rfl
    have hM2 (s : Fin b → Bool) : (fun i => schur M s (Sum.inl i) (Sum.inr ())) = push H s x := by
      ext i
      simp only [push, schur, Matrix.sub_apply, mulVec_mulVec]
      rfl
    rw [obs_read eta_hom hK hw', obs_read eta_hom hK le_rfl, ← sum_sub_distrib]
    calc _ ≤ ∑ s, mass H.toBlocks₁₁ s * (2 * (ρ b ^ t * r' s)) := by
          refine sum_le_sum fun s _ => ?_
          rw [← mul_sub, ← hM, m1]
          by_cases h : mass H.toBlocks₁₁ s = 0
          · rw [h, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ (cH.layer.mass_nonneg s)
            refine ih w' n' e' hw' (schur M s) (r' s) (cM.schur ?_) (hB.read s) ?_
            · rw [m1]; exact pdet_ne cH.layer.herm h
            · rw [hM1, hM2]; exact h1 s h
      _ = 2 * ρ b ^ t * ∑ s, mass H.toBlocks₁₁ s * r' s := by
          rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
      _ ≤ 2 * ρ b ^ t * (ρ b * r) := by
          rw [Fintype.card_fin] at h2
          exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) (pow_nonneg (ρ_pos hb).le t))
      _ = _ := by rw [pow_succ]; ring

/-- The column of the target has length at most 1/2. -/
lemma col_half {n : ℕ} {K : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜} (hK : Contr K) :
    nrm (fun i => K (Sum.inl i) (Sum.inr ())) ≤ 1 / 2 := by
  have h := col_sq hK (Sum.inr ())
  rw [Fintype.sum_sum_type] at h
  simp only [univ_unique, sum_singleton] at h
  rw [show (default : Unit) = () from rfl] at h
  have a := RCLike.re_le_norm (K (Sum.inr ()) (Sum.inr ()))
  refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
  rw [nrm_sq]
  nlinarith [sq_nonneg (‖K (Sum.inr ()) (Sum.inr ())‖ - 1 / 2)]

/-! ## The process -/

variable {n b w : ℕ} {μ : Measure (Fin n → Bool)} {K : Matrix (Fin n) (Fin n) ℂ}

lemma IsKernel.contr (h : IsKernel b K) : Contr K := ⟨h.pos, h.co⟩

/-- Every kernel has exactly one process, so no loss in the definition of L is hypothetical. -/
theorem IsKernel.existsUnique (h : IsKernel b K) : ∃! μ : Measure (Fin n → Bool), IsDPP μ K :=
  existsUnique_dpp h.contr

lemma IsKernel.banded (h : IsKernel b K) (i : Fin n) :
    Banded b (K.submatrix (back i) (back i)) := by
  refine ⟨fun a c hac => h.range _ _ ?_, fun a ha => h.range _ _ ?_, fun a ha => h.range _ _ ?_⟩
  all_goals
    simp only [back, Sum.elim_inl, Sum.elim_inr]
    rw [lt_abs]
    omega

/-- The loss is nonnegative. -/
theorem loss_nonneg (hK : IsKernel b K) (hμ : IsDPP μ K) (i : Fin n) (w : ℕ) : 0 ≤ loss μ i w := by
  rcases le_total w i with hw | hw
  · rw [hμ.loss_eq i hw, sub_nonneg]
    exact near_mono eta_persp hw le_rfl (hK.contr.sub (back_inj i))
  · rw [loss_zero μ i hw]

theorem loss_le_log_two (hK : IsKernel b K) (hμ : IsDPP μ K) (i : Fin n) (w : ℕ) :
    loss μ i w ≤ Real.log 2 := by
  rcases le_total w i with hw | hw
  · have cK := hK.contr.sub (back_inj i)
    rw [hμ.loss_eq i hw]
    set M := K.submatrix (back i) (back i)
    have a : 0 ≤ Obs eta M (near le_rfl) (Sum.inr ()) :=
      sum_nonneg fun s _ => eta_nonneg ((cK.sub (near_inj le_rfl)).mass_nonneg _)
        ((cK.sub (near_inj le_rfl)).mass_nonneg _)
    have b : Obs eta M (near hw) (Sum.inr ()) ≤
        Obs eta M (near (w := 0) (n := i) (Nat.zero_le _)) (Sum.inr ()) :=
      near_mono eta_persp (Nat.zero_le w) hw cK
    rw [obs_empty (ι := Fin 0)] at b
    set p := RCLike.re (M (Sum.inr ()) (Sum.inr ()))
    have p0 : 0 ≤ p ∧ p ≤ 1 := by
      have h := col_sq cK (Sum.inr ())
      have h' := col_sq cK.compl (Sum.inr ())
      have h0 := (sum_nonneg fun v _ => sq_nonneg _).trans h
      have h1 := (sum_nonneg fun v _ => sq_nonneg _).trans h'
      rw [Matrix.sub_apply, Matrix.one_apply_eq, map_sub, RCLike.one_re] at h1
      exact ⟨h0, by linarith⟩
    have c := eta_le_log_two p0.1 (sub_nonneg.mpr p0.2)
    rw [add_sub_cancel, one_mul] at c
    change Obs eta M (near hw) (Sum.inr ()) - Obs eta M (near le_rfl) (Sum.inr ()) ≤ _
    linarith
  · rw [loss_zero μ i hw]; positivity

theorem loss_le_pow (hb : 1 ≤ b) (hK : IsKernel b K) (hμ : IsDPP μ K) (i : Fin n) (w : ℕ) :
    loss μ i w ≤ √2 * ρ b ^ (w / b) := by
  rcases le_total w i with hw | hw
  · have cK := hK.contr.sub (back_inj i)
    rw [hμ.loss_eq i hw]
    set M := K.submatrix (back i) (back i)
    have tb : w / b * b ≤ w := Nat.div_mul_le_self w b
    have a : Obs eta M (near hw) (Sum.inr ()) ≤ Obs eta M (near (tb.trans hw)) (Sum.inr ()) :=
      near_mono eta_persp tb hw cK
    have d := decay hb (w / b) _ _ rfl (tb.trans hw) M _ cK (hK.banded i)
      (cost_trial (cK.sub Sum.inl_injective) _)
    have h := col_half cK
    have r0 := pow_nonneg (ρ_pos hb).le (w / b)
    change Obs eta M (near hw) (Sum.inr ()) - Obs eta M (near le_rfl) (Sum.inr ()) ≤ _
    have := mul_le_mul_of_nonneg_left h (mul_nonneg r0 (Real.sqrt_nonneg 2))
    linarith
  · rw [loss_zero μ i hw]
    exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (ρ_pos hb).le _)

lemma losses_nonempty (b w : ℕ) : (losses b w).Nonempty := by
  have hK : IsKernel b (0 : Matrix (Fin 1) (Fin 1) ℂ) :=
    ⟨PosSemidef.zero, by rw [sub_zero]; exact PosSemidef.one, fun _ _ _ => rfl⟩
  obtain ⟨μ, hμ, -⟩ := existsUnique_dpp hK.contr
  exact ⟨_, 1, 0, μ, 0, hK, hμ, rfl⟩

lemma losses_bdd (b w : ℕ) : BddAbove (losses b w) := by
  refine ⟨Real.log 2, ?_⟩
  rintro r ⟨n, K, μ, i, hK, hμ, rfl⟩
  exact loss_le_log_two hK hμ i w

/-- Stage 1. -/
theorem upper : Upper := by
  intro b w hb
  have lub := isLUB_csSup (losses_nonempty b w) (losses_bdd b w)
  refine ⟨lub, lub.2 ?_, (min_le_right _ _).trans (rate hb w)⟩
  rintro r ⟨n, K, μ, i, hK, hμ, rfl⟩
  exact le_min (loss_le_log_two hK hμ i w) (loss_le_pow hb hK hμ i w)

end Bandwidth

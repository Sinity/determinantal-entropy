import DirectShift
import FiveWitness

/-!
# A range-two window law above 0.36127578

The return with n internal absences corresponds to gap n+1 in §2 of
Sinity, *How dense can a finitely dependent hard-core process be?*.
The 29 tested powers cover gaps 2 through 30. The power identity
supplies gap 31 and all subsequent lengths.
-/

noncomputable section
namespace HardCoreTransfer.DirectLift

open IntShift FiveLift ConeShift

def rays (i : Fin 286) : V := vec (IntPanel.ray i)

theorem ones_mem : model.e ∈ span rays := by
  have he : rays 285 = model.e := by
    funext k
    change (IntPanel.ray 285 k : ℝ) = (e k : ℝ)
    rw [IntPanel.ray_e]
    rfl
  exact he ▸ ray_mem rays 285

theorem ray_pos (i : Fin 286) : 0 < model.w (rays i) := by
  change 0 < (S : ℝ)⁻¹ * row w (vec (IntPanel.ray i))
  rw [row5_vec, weight_eq]
  exact mul_pos (inv_pos.mpr scale_pos) (Int.cast_pos.mpr (IntPanel.w_pos i))

/-- The denominator is positive. The four off-centre coefficients can
vanish, including when several faces meet. -/
theorem combination_mem {D : Fin 5 → Fin 5 → ℤ} {i : Fin 286}
    (h : IntPanel.Combination D i) : lin D (rays i) ∈ span rays := by
  obtain ⟨d, a, b, c, s, q, u, v, t, l, hd, ha, hb, hc, hs, hq, eq⟩ := h
  refine mem_of_scaled_mix (d := (d : ℝ)) (Int.cast_pos.mpr hd)
    [(285, a), (u, b), (v, c), (t, s), (l, q)] ?_ ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact Int.cast_nonneg ha.le
    · exact Int.cast_nonneg hb
    · exact Int.cast_nonneg hc
    · exact Int.cast_nonneg hs
    · exact Int.cast_nonneg hq
  · funext k
    simp only [mix, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rays,
      lin_apply, row5_vec, dot5, vec, Int.cast_add, Int.cast_mul]
    simpa only [Int.cast_mul, Int.cast_add] using congrArg (fun z : ℤ => (z : ℝ)) (eq k)

theorem gap_action (n : ℕ) (hn : n ≤ 30) (v : V) :
    lin (gap power n) v = P (lin X) model.U (lin Q) n v := by
  rw [gap, power_eq n hn, lin_mul11, lin_mul11, power_action]
  rfl

theorem panel_mem (n : ℕ) (lo : 0 < n) (hi : n < 30) (i : Fin 286) :
    P (lin X) model.U (lin Q) n (rays i) ∈ span rays := by
  have hu : n ≤ 29 := Nat.le_of_lt_succ hi
  have h := combination_mem (IntPanel.containsP n lo hu i)
  rwa [panelP n lo hu, gap_action n (by omega)] at h

/-- At gap three each generator maps to a positive multiple of e.
The other four coefficients in a frame can therefore be zero. -/
theorem third_return (i : Fin 286) :
    ∃ c : ℝ, 0 < c ∧ P (lin X) model.U (lin Q) 2 (rays i) = c • model.e := by
  refine ⟨(S : ℝ) ^ (2 + 1) * (model.p * model.w (rays i)),
    mul_pos (pow_pos scale_pos _) (mul_pos model.pos (ray_pos i)), ?_⟩
  rw [scaled_P X_action Q_action, ← smul_smul]
  exact congrArg (fun v => (S : ℝ) ^ (2 + 1) • v) (model.RBBU (rays i))

theorem preserves (n : ℕ) (v : V) (hv : v ∈ span rays) :
    model.R ((model.B^[n]) (model.U v)) ∈ span rays :=
  DirectLift.shift.scaled_preserves model scale_pos X_action Q_action panel_mem n v hv

theorem windowLaw : WindowLaw model.W ∧ model.W [some true] = (361275780001 : ℝ) / 10^12 :=
  ⟨model.windowLaw _ (span_cone rays).zero (span_cone rays).add (span_cone rays).smul
    ones_mem (nonneg_on_span model.w (fun i => (ray_pos i).le)) preserves,
    model.density.trans density_eq⟩

theorem exists_windowLaw :
    ∃ W, WindowLaw W ∧ W [some true] = (361275780001 : ℝ) / 10^12 :=
  ⟨model.W, windowLaw⟩

theorem strict_windowLaw :
    ∃ W, WindowLaw W ∧ (36127578 : ℝ) / 10^8 < W [some true] :=
  ⟨model.W, windowLaw.1, model.density.symm ▸ density_strict⟩

end HardCoreTransfer.DirectLift

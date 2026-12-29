import WindowLaw

/-! Interface and boundary checks for the window lemma. -/

open MeasureTheory
namespace HardCoreTransfer.Check

theorem unbundled (W : List (Option Bool) → ℝ)
    (pos : ∀ a, 0 ≤ W a) (nil : W [] = 1)
    (left : ∀ a, W (none :: a) = W a) (right : ∀ a, W (a ++ [none]) = W a)
    (split : ∀ a b, W (a ++ none :: b) =
      W (a ++ some false :: b) + W (a ++ some true :: b))
    (ex : W [some true, some true] = 0)
    (gap : ∀ a b, W (a ++ none :: none :: b) = W a * W b) :
    ∃ μ : Measure (ℤ → Bool), IsProbabilityMeasure μ ∧
      Renewal.HardCore (fun i x => x i) μ ∧ μ.real {x | x 0 = true} = W [some true] ∧
      ∀ (l : ℤ) (w : List (Option Bool)),
        μ.real {x | ∀ (k : ℕ) (b : Bool), w[k]? = some (some b) → x (l+k) = b} = W w := by
  have law : WindowLaw W := ⟨pos, nil, left, right, split, ex, gap⟩
  obtain ⟨μ, hc, d, m⟩ := law.exists_realization
  exact ⟨μ, hc.probability, hc, d, m⟩

theorem emptyMask (l : ℤ) : maskEvent l [] = Set.univ := by
  ext x
  simp [maskEvent]

theorem mixedMask :
    maskEvent (-2) [some false, none, some true] =
      {x | x (-2) = false ∧ x 0 = true} := by
  ext x
  constructor
  · intro h
    exact ⟨h 0 false rfl, h 2 true rfl⟩
  · rintro ⟨h₀, h₂⟩ k b hk
    have e : k = 0 ∨ k = 1 ∨ k = 2 := by
      have := (List.getElem?_eq_some_iff.mp hk).choose
      simp only [List.length_cons, List.length_nil] at this
      omega
    rcases e with rfl | rfl | rfl
    · simp at hk
      subst b
      exact h₀
    · simp at hk
    · simp at hk
      subst b
      exact h₂

/-- Two interleaved selections at the exact separation threshold. -/
theorem interleaving {W : List (Option Bool) → ℝ} (h : WindowLaw W) (x : ℤ → Bool) :
    WindowLaw.weight W ({-5, 1} ∪ {-2, 4}) x =
      WindowLaw.weight W {-5, 1} x * WindowLaw.weight W {-2, 4} x := by
  apply h.weight_union
  intro i hi j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rw [le_abs]
  omega

noncomputable def vacant (w : List (Option Bool)) : ℝ :=
  if some true ∈ w then 0 else 1

theorem vacant_law : WindowLaw vacant where
  nonneg a := by unfold vacant; split <;> simp
  empty := by simp [vacant]
  left a := by simp [vacant]
  right a := by simp [vacant]
  split a b := by simp [vacant]
  exclusion := by simp [vacant]
  gap a b := by
    by_cases ha : some true ∈ a <;> by_cases hb : some true ∈ b <;> simp [vacant, ha, hb]

theorem zero_density :
    ∃ μ : Measure (ℤ → Bool), Renewal.HardCore (fun i x => x i) μ ∧
      Renewal.density (fun i x => x i) μ = 0 := by
  simpa [vacant] using vacant_law.exists_hardCore

#print axioms WindowLaw.readWindow_eq
#print axioms WindowLaw.mask_cylinder
#print axioms WindowLaw.cylinder_split
#print axioms WindowLaw.cylinder_disjoint
#print axioms WindowLaw.fill_preimage
#print axioms WindowLaw.weight_eq
#print axioms WindowLaw.weight_split
#print axioms WindowLaw.weight_cut
#print axioms WindowLaw.weight_union
#print axioms WindowLaw.finiteLaw_apply
#print axioms WindowLaw.finiteLaw_probability
#print axioms WindowLaw.finiteLaw_restrict
#print axioms WindowLaw.projective
#print axioms WindowLaw.exists_measure
#print axioms WindowLaw.measurableSet_maskEvent
#print axioms WindowLaw.weight_translate
#print axioms WindowLaw.hardCore_of_ones
#print axioms WindowLaw.exists_realization
#print axioms WindowLaw.exists_hardCore
#print axioms unbundled
#print axioms emptyMask
#print axioms mixedMask
#print axioms interleaving
#print axioms zero_density

end HardCoreTransfer.Check

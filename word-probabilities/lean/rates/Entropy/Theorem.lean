import Entropy.Uniform
import Entropy.Dimension

/-! Theorem 1 for the circle: one limit curve gives both the uniform entropy rates and
    every L^q-dimension above order one. -/
noncomputable section
namespace Entropy
open Finset Filter Topology MeasureTheory
open Rate (Shift)
open scoped ENNReal

theorem Symbol.rates_and_dimension (s : Symbol 1) {μ : Measure (Shift 1 → Bool)}
    (hμ : IsDPP μ s.kernel) {ν : Measure (ℕ → Bool)} (hν : IsDPP ν s.oneSided) :
    ∃ h : ℝ≥0∞ → ℝ,
      (∀ a : ℝ≥0∞, a ≠ 0 → ∀ F : ℕ → Finset (Shift 1), (∀ n, (F n).Nonempty) → IsFolner F →
        TendstoUniformlyOn (fun n q => renyi q (F n) (word μ (F n)) / #(F n)) h atTop
          (Set.Icc a ⊤)) ∧
      ∀ q : ℝ, 1 < q →
        Tendsto (fun r => Real.log (∫ x, ν.real {y | pdist x y ≤ r} ^ (q - 1) ∂ν) /
          ((q - 1) * Real.log r)) (𝓝[>] 0) (𝓝 (h (ENNReal.ofReal q) / Real.log 2)) ∧
        Tendsto (fun r => Real.log (∫ x, ν.real {y | pdist x y < r} ^ (q - 1) ∂ν) /
          ((q - 1) * Real.log r)) (𝓝[>] 0) (𝓝 (h (ENNReal.ofReal q) / Real.log 2)) := by
  obtain ⟨h, uni, -, -⟩ := s.entropy_rate_uniform hμ
  refine ⟨h, uni, fun q hq => ?_⟩
  obtain ⟨L, hL, c, o⟩ := s.dimension hν hq
  have q0 : ENNReal.ofReal q ≠ 0 := by simpa using (by linarith : 0 < q)
  have q1 : ENNReal.ofReal q ≠ 1 := by simpa using hq.ne'
  have e : h (ENNReal.ofReal q) = L := by
    have a := (uni _ q0 _ cube_nonempty cube_folner.symm).tendsto_at
      (Set.mem_Icc.mpr ⟨le_rfl, le_top⟩)
    refine tendsto_nhds_unique a ((hL _ cube_nonempty cube_folner.symm).congr fun n => ?_)
    rw [hμ.word_eq]
    simp only [renyi, ENNReal.ofReal_ne_top, q1, ↓reduceIte,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ q)]
    rfl
  rw [e]
  exact ⟨c, o⟩

end Entropy
#print axioms Entropy.Symbol.rates_and_dimension

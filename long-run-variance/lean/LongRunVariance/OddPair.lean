import LongRunVariance.InteriorWalk
import LongRunVariance.WalkExpansion

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
variable {m n : ℕ} {R N C : ℝ} {A : ℤ → ℝ}

def pairEmbed (p : (Fin m → ℤ) × (Fin n → ℤ)) := (oddSteps p.1,oddSteps p.2)

lemma pairEmbed_inj : Function.Injective (pairEmbed (m := m) (n := n)) := by
  intro p q e
  exact Prod.ext (oddSteps_inj (congrArg Prod.fst e)) (oddSteps_inj (congrArg Prod.snd e))

theorem odd_pair (hr : 0 < R) (hn : 0 ≤ N) (strip : Strip (onOdd A) R C)
    (L : ℝ) (x : Fin m → Controlled R) (y : Fin n → Controlled R)
    (w : ℝ) (u : ℤ → ℤ → ℝ) :
    let ls := fun i => layer hr hn strip L false (x i)
    let rs := fun i => layer hr hn strip L false (y i)
    HasSum (walkPair ls rs w u ∘ pairEmbed) (broadTest (endpoint ls) (endpoint rs) w u) := by
  intro ls rs
  refine (pairEmbed_inj.hasSum_iff ?_).mpr (walk_expansion ls rs w u)
  intro p hp
  by_cases a : walk ls p.1 = 0
  · simp [walkPair,a]
  by_cases b : walk rs p.2 = 0
  · simp [walkPair,b]
  obtain ⟨v,hv⟩ := interior_support hr hn strip L x a
  obtain ⟨q,hq⟩ := interior_support hr hn strip L y b
  exact (hp ⟨(v,q),Prod.ext hv hq⟩).elim

#print axioms odd_pair
end
end LongRunVariance.Symbol.Propagation

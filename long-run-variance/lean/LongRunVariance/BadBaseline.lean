import LongRunVariance.GapScores
import LongRunVariance.GapPrice

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {R N L T η : ℝ}

def controlledLabels (R N L : ℝ) (s : Fin (n+1) → ℤ) : Set (Label n) :=
  {y | GoodLevels R N L s y.2}

theorem large_gap (s : Fin (n+1) → ℤ) (y : Label n)
    (bad : y ∉ controlledLabels R N L s) :
    ∃ g : Gap y.1.val, 1/(4*R) < |g.score y.2 s N L| := by
  by_contra! h
  apply bad
  intro j
  constructor
  · intro i
    simpa only [front_score] using h (frontGap j i)
  · intro i
    simpa only [back_score] using h (backGap j i)

theorem bad_baseline (s : Fin (n+1) → ℤ) (hn : 1 ≤ N) (he : N = log (n+1:ℝ))
    (hr : R = 100*N) (ht : 1 ≤ T) (hT : T = 100000*R*N) (hl : L^2 = (n+1:ℝ)*T^2)
    (ep : 0 < η) (eu : η < 1) (price : log (T/(η*smallC)) ≤ 20*N) :
    Charged (n+1) (comparison η T N L s)
      (fun y : ↥((controlledLabels R N L s)ᶜ) => comparison η T N L s y) := by
  apply single_charge
  intro y
  obtain ⟨g,b⟩ := large_gap s y.val y.property
  have rp : 0 < R := by linarith
  have p : 1/(100*R) ≤ N := by
    apply le_trans _ hn
    rw [div_le_iff₀ (by positivity)]
    linarith
  have u : 1/(100*R) ≤ |g.score y.val.2 s N L| :=
    le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) b.le
  have q : T*(1/(100*R)) = 1000*N := by rw [hT]; field_simp; ring
  obtain ⟨z,l,a⟩ := g.improve y.val.1.property y.val.2 s hn ht hl q p u
  refine ⟨g,z,?_⟩
  rw [← he]
  exact g.pay y.val.1.property y.val.2 s hn ht ep eu price z l a

#print axioms bad_baseline
end
end LongRunVariance.Symbol.Propagation

import LongRunVariance.Tilt

noncomputable section
namespace LongRunVariance.Symbol
open Real Finset

def running (a : ℕ → ℝ) (r : ℕ) := ∑ i ∈ range r, a i

def hit (τ : ℝ) (a : ℕ → ℝ) (m r : ℕ) := r ≤ m ∧ (τ ≤ |running a r| ∨ r = m)

def cutLength (τ : ℝ) (a : ℕ → ℝ) (m : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ r, hit τ a m r from ⟨m,le_rfl,Or.inr rfl⟩)

theorem first_hit (τ : ℝ) (a : ℕ → ℝ) (m : ℕ) :
    hit τ a m (cutLength τ a m) ∧ ∀ r < cutLength τ a m, |running a r| < τ := by
  classical
  have ex : ∃ r, hit τ a m r := ⟨m,le_rfl,Or.inr rfl⟩
  have h := Nat.find_spec ex
  refine ⟨h,fun r hr => lt_of_not_ge fun g => ?_⟩
  exact Nat.find_min ex hr ⟨(le_of_lt hr).trans h.1,Or.inl g⟩

lemma cut_positive {τ : ℝ} (ht : 0 < τ) (a : ℕ → ℝ) {m : ℕ} (hm : 0 < m) :
    0 < cutLength τ a m := by
  have h := (first_hit τ a m).1.2
  apply Nat.pos_of_ne_zero
  intro e
  rw [e] at h
  simp [running,ht.not_ge,hm.ne'] at h
  <;> omega

theorem cut_control {τ : ℝ} (ht : 0 < τ) (a : ℕ → ℝ) (m : ℕ)
    (bound : ∀ i < m, |a i| ≤ τ) (r : ℕ) (hr : r ≤ cutLength τ a m) :
    |running a r| ≤ 2*τ := by
  cases r with
  | zero => simp [running,ht.le]
  | succ i =>
    obtain ⟨h,g⟩ := first_hit τ a m
    have le : i < cutLength τ a m := hr
    rw [running,sum_range_succ]
    exact (abs_add_le _ _).trans (by
      change |running a i| + |a i| ≤ 2*τ
      linarith [g i le,bound i (le.trans_le h.1)])

lemma cut_active {τ : ℝ} {a : ℕ → ℝ} {m : ℕ}
    (bad : ∃ r ≤ m, τ ≤ |running a r|) : τ ≤ |running a (cutLength τ a m)| := by
  obtain ⟨r,hr,h⟩ := bad
  obtain ⟨⟨_,e⟩,g⟩ := first_hit τ a m
  rcases e with ha|ha
  · exact ha
  · have l := le_of_not_gt fun q => (g r q).not_ge h
    rwa [le_antisymm l (hr.trans ha.ge)]

lemma no_zero_crossing {τ : ℝ} (a : ℕ → ℝ) (m : ℕ) (i : ℕ)
    (e : cutLength τ a m = i+1) (active : τ ≤ |running a (cutLength τ a m)|) :
    a i ≠ 0 := by
  intro q
  have g := (first_hit τ a m).2 i (by omega)
  rw [e,running,sum_range_succ,q,add_zero] at active
  exact g.not_ge active

lemma score_small {N L τ : ℝ} (hn : 0 ≤ N) (hl : 0 < L) (h : N/L ≤ τ) (z u : ℝ) :
    |edgeScore N L z u| ≤ τ := by
  rw [edgeScore,abs_mul,abs_of_nonneg (by positivity : 0 ≤ N/L)]
  exact (mul_le_of_le_one_right (by positivity) (score_abs _)).trans h

#print axioms cut_control
#print axioms cut_active
#print axioms no_zero_crossing
end LongRunVariance.Symbol

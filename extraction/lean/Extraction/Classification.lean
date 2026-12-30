import Extraction.Patterns

noncomputable section
namespace Extraction
open MeasureTheory List Set Filter
variable {I : List Bool} {ρ : ∀ n, Tuple n → ℝ} {w : ℝ → ℝ} {c : ℝ}

lemma all_selected (h : I.count true = I.length) : I = replicate (I.count true) true := by
  induction I with
  | nil => rfl
  | cons b I ih =>
    have g := count_bools I
    cases b
    · simp at h
      omega
    · simp at h
      rw [count_cons_self,replicate_succ,← ih h]

theorem RankLaw.full (h : RankLaw I ρ w c) (size : I.count true = I.length)
    (hw : ∀ t, 0 ≤ w t) (hm : Measurable w) (hs : volume {t | 0 < w t} ≠ 0)
    (moment : ∀ i ≤ 2*(I.length-1), Integrable (fun z : ℝ => z^i * w z)) :
    Scalar ρ := by
  have t : TopLaw I ρ w c := h.top
  rw [all_selected size] at t
  rw [← size] at moment
  exact scalar_full w hw hm hs moment ρ c h.empty
    (Eventually.of_forall (full_top t)) h.above h.contract

/-- Each bit specifies whether to keep that rank in the ordered ensemble.
The kernel may be complex and need not be symmetric or a projection. -/
theorem classification (h : RankLaw I ρ w c) (cp : 0 < c)
    {J : Set ℝ} [jo : J.OrdConnected] (o : IsOpen J) (p : J.Nonempty)
    (hm : Measurable w) (hn : ∀ t, 0 ≤ w t)
    (hp : ∀ t ∈ J, 0 < w t) (hc : ∀ t ∈ J, ContinuousAt w t)
    (moment : ∀ i ≤ 2*(I.length-1), Integrable (fun z : ℝ => z^i * w z)) :
    Scalar ρ ↔ I.count true ≤ 1 ∨ I.count true = I.length := by
  constructor
  · intro s
    by_contra! bad
    rcases patterns I with ⟨l,m,u,rfl⟩|⟨A,B,r,hr,rfl⟩
    · have cnt := segment_count l m u
      have len : (segment l m u).length = l+m+u := by simp [segment,Nat.add_assoc]
      obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2,by omega⟩
      have eq : (segment l (k+2) u).length = tailSize k l u := by unfold tailSize; omega
      rw [eq] at moment
      exact proper_block (h.last cnt) o p w hn hp cp (l := l) (u := u) (by omega)
        moment (fun v hv => block_top h.top v hv.1 moment) h.reversal s
    · obtain ⟨e,g⟩ := gap_pattern A B r
      have law : TopLaw (A ++ hole r ++ B) ρ w c := h.top
      rw [g] at law
      have len : (A ++ hole r ++ B).length =
          (r+2)+((A++B).count true+(A++B).count false) := by
        rw [count_bools]
        simp [hole]
        omega
      rw [len] at moment
      exact interior_gap (h.last (gap_count A B r)) hr o p w hm hn hp hc A.length e cp
        moment (fun a z hz _ hx _ hy xy => gap_top _ _ _ law a z hz.1 hx.2 hy.2 xy) s
  · rintro (small|full)
    · exact h.small small
    have hs : volume {t | 0 < w t} ≠ 0 :=
      ne_of_gt ((o.measure_pos volume p).trans_le (measure_mono (fun t ht => hp t ht)))
    exact h.full full hn hm hs moment

#print axioms classification
end Extraction

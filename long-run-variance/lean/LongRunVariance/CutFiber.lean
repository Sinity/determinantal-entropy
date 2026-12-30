import LongRunVariance.CutRead

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Finset
variable {τ : ℝ} {a : ℤ → ℕ → ℝ} {m b : ℕ} {u : ℤ} {ps : List Piece}

lemma follow_of_delta {x : ℕ → ℤ} (h : Traversal τ a b m u ps) (start : u = x b)
    (d : ∀ p ∈ ps, p.delta = x (p.start+p.len)-x p.start) :
    ∀ p ∈ ps, follows x p := by
  induction h with
  | done => simp
  | @cons b m u e ps hm tail ih =>
    let p := nextPiece τ a b m u e
    have eq : e = x (b+p.len)-x b := d p List.mem_cons_self
    have step : u+e = x (b+p.len) := by omega
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨start,eq⟩
    · exact ih step (fun i hi => d i (List.mem_cons_of_mem _ hi)) q hq

theorem cut_fiber (h : Traversal τ a 0 m u ps) (v : Fin m → ℤ) :
    (∀ p ∈ ps, follows (pathAt u v) p) ↔
      ∀ i, displacement (oddSteps (cutRead h v i)) = (ps.get i).delta := by
  constructor
  · intro g i
    rw [← read_delta]
    exact (g _ (List.get_mem ps i)).2.symm
  · intro g
    apply follow_of_delta h (path_zero _ _).symm
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    exact (g i).symm.trans (read_delta h v i).symm

theorem unique_cut (ht : 0 < τ) (a : ℤ → ℕ → ℝ) (u : ℤ) (v : Fin m → ℤ) :
    ∃! ps, Traversal τ a 0 m u ps ∧ ∀ p ∈ ps, follows (pathAt u v) p := by
  obtain ⟨ps,g,b,_⟩ := cut_path ht a (pathAt u v) 0 m
  rw [path_zero] at g
  exact ⟨ps,⟨g,b⟩,fun qs q => q.1.path_unique g q.2 b⟩

#print axioms cut_fiber
#print axioms unique_cut
end
end LongRunVariance.Symbol.Propagation

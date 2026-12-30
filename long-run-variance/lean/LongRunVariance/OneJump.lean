import LongRunVariance.Baseline

noncomputable section
namespace LongRunVariance.Symbol
open Finset
variable {n : ℕ}

def oneMask (i : Fin (n+1)) : Mask n := fun j => decide (j = i)

@[simp] lemma jumps_one (i : Fin (n+1)) : jumps (oneMask i) = {i} := by
  ext j
  simp [jumps,oneMask]

def singletonLabel (i : Fin (n+1)) : Label n :=
  ⟨⟨oneMask i,by simp⟩,fun _ => 0⟩

lemma singleton_inj : Function.Injective (singletonLabel (n := n)) := by
  intro i j h
  have g : jumps (oneMask i) = jumps (oneMask j) := congrArg (fun y : Label n => jumps y.1.val) h
  simpa using g

def ending (s : Fin (n+1) → ℤ) := doubled (s (Fin.last n)) (Fin.last n)

lemma plateau_one (s : Fin (n+1) → ℤ) (i j : Fin (n+1)) :
    plateau (oneMask i) s (singletonLabel i).2 j = if i ≤ j then ending s else 0 := by
  have g : ¬ later (oneMask i) i := by simp [later]
  by_cases h : i ≤ j
  · have eq : (jumps (oneMask i)).filter (· ≤ j) = {i} := by
      ext k
      simp only [jumps_one,mem_filter,mem_singleton]
      exact ⟨And.left,fun e => ⟨e,e.symm ▸ h⟩⟩
    simp only [plateau,eq,if_pos h]
    simp [levelAt,g,ending]
  · have eq : (jumps (oneMask i)).filter (· ≤ j) = ∅ := by
      ext k
      simp only [jumps_one,mem_filter,mem_singleton,notMem_empty,iff_false]
      rintro ⟨rfl,a⟩
      contradiction
    simp only [plateau,eq,if_neg h]
    simp

lemma rise_one (s : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    rise (oneMask i) s (singletonLabel i).2 i = ending s := by
  unfold rise
  rw [plateau_one]
  have eq : (jumps (oneMask i)).filter (· < i) = ∅ := by
    ext k
    simp only [jumps_one,mem_filter,mem_singleton,notMem_empty,iff_false]
    rintro ⟨rfl,a⟩
    exact lt_irrefl _ a
  simp only [beforeLevel,eq]
  simp

lemma baseline_one (η : ℝ) (b p : ℤ → ℝ) (s : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    baseline η b p s (singletonLabel i) =
      (1-η)^n * (η*b (ending s)) *
        ∏ j : Fin n, p (doubled (s j.castSucc) j.castSucc -
          (if i ≤ j.castSucc then ending s else 0)) := by
  unfold baseline
  change (∏ j, component η (fun _ => 1) b (oneMask i j)
    (rise (oneMask i) s (singletonLabel i).2 j)) *
    (∏ j : Fin n, p (doubled (s j.castSucc) j.castSucc -
      plateau (oneMask i) s (singletonLabel i).2 j.castSucc)) = _
  simp_rw [plateau_one]
  congr 1
  rw [← prod_erase_mul _ _ (mem_univ i),rise_one]
  have e : (∏ j ∈ univ.erase i, component η (fun _ => 1) b (oneMask i j)
      (rise (oneMask i) s (singletonLabel i).2 j)) = ∏ _j ∈ univ.erase i, (1-η) := by
    refine prod_congr rfl fun j hj => ?_
    simp [component,oneMask,(mem_erase.mp hj).1]
  rw [e,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  simp [component,oneMask]

lemma all_singletons {W : Label n → ℝ} {a : ℝ} (h : HasSum W a) (pos : ∀ i, 0 < W i) :
    0 < a ∧ ∑ i, W (singletonLabel i) ≤ a := by
  classical
  have g := h.summable.sum_le_tsum (univ.image singletonLabel) (fun i _ => (pos i).le)
  rw [sum_image singleton_inj.injOn,h.tsum_eq] at g
  exact ⟨lt_of_lt_of_le (sum_pos (fun _ _ => pos _) univ_nonempty) g,g⟩

#print axioms baseline_one
#print axioms all_singletons
end LongRunVariance.Symbol

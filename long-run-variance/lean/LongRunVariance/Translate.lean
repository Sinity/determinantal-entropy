import LongRunVariance.Strip

namespace LongRunVariance.Symbol.Propagation
noncomputable section

def recenter (i : ℤ) (l : Layer) : Layer :=
  ⟨l.kernel,fun j => l.diagonal (j+i),l.finite,fun _ => l.contract _⟩

lemma recenter_step (i : ℤ) (l : Layer) (v : ℤ → ℂ) (j : ℤ) :
    (recenter i l).step (fun k => v (k+i)) j = l.step v (j+i) := by
  simp only [recenter,Layer.step,convolve]
  congr 1
  apply tsum_congr
  intro k
  rw [show j-k+i = j+i-k by omega]

lemma recenter_prop (i : ℤ) (ls : List Layer) (v : ℤ → ℂ) :
    propagate (fun k => v (k+i)) (ls.map (recenter i)) =
      fun j => propagate v ls (j+i) := by
  induction ls generalizing v with
  | nil => rfl
  | cons l ls ih =>
    rw [List.map_cons,propagate,propagate]
    rw [show (recenter i l).step (fun k => v (k+i)) = fun j => l.step v (j+i) from
      funext (recenter_step i l v)]
    exact ih _

theorem entry_from {R C : ℝ} {a : ℤ → ℂ} (hr : 0 < R) (hc : 0 ≤ C)
    (strip : Strip a R C) (ls : List Layer) (h : ∀ l ∈ ls, Built a R l)
    (i j : ℤ) :
    ‖propagate (pointMass i) ls j‖ ≤ C^ls.length * Real.exp (-3*|((j-i:ℤ):ℝ)/2|/(4*R)) := by
  have g : ∀ l ∈ ls.map (recenter i), Built a R l := by
    intro l hl
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
    exact h r hr
  have e := recenter_prop i ls (pointMass i)
  rw [show (fun k => pointMass i (k+i)) = pointMass 0 by funext k; simp [pointMass]] at e
  have b := strip_entry hr hc strip _ g (j-i)
  simp only [e,List.length_map,sub_add_cancel] at b
  exact b

#print axioms entry_from
end
end LongRunVariance.Symbol.Propagation

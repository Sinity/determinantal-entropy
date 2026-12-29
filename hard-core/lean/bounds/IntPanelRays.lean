import IntPanelData

namespace HardCoreTransfer.IntPanel

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem generators_length : generators.length = 286 := by decide +kernel

theorem matrices_length : matrices.length = 29 := by decide +kernel

theorem gen_mem (i : Fin 286) : gen i ∈ generators :=
  getD_mem (generators_length.symm ▸ i.isLt : i.val < generators.length) _

/-- The extra generator is the unscaled vector of ones. -/
theorem ray_e (k : Fin 5) : ray 285 k = 1 := by
  have h : gen 285 = ⟨1, 1, 1, 1, 1⟩ := by decide +kernel
  rw [ray, h]
  obtain ⟨k, hk⟩ := k
  match k with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | _ + 5 => omega

private theorem positive : generators.all (fun v => decide (0 < weight.dot v)) = true := by
  decide +kernel

/-- Strict positivity for the integer row S w. -/
theorem w_pos (i : Fin 286) :
    0 < w 0 * ray i 0 + w 1 * ray i 1 + w 2 * ray i 2 + w 3 * ray i 3 + w 4 * ray i 4 :=
  of_decide_eq_true (List.all_eq_true.mp positive _ (gen_mem i))

end HardCoreTransfer.IntPanel

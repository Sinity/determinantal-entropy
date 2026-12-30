import Extraction.Probe

noncomputable section
namespace Extraction
open MeasureTheory Set Matrix Filter Topology
variable {S : Set ℝ} {μ : Measure S} [SigmaFinite μ] [NeZero μ]
    [Measure.IsOpenPosMeasure μ] {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} {R : I → S → ℂ} {C : S → I → ℂ} {K : S → S → ℂ}
    {P G : S → S → ℝ} {r : ℕ}

theorem Pinned.no_collision (h : Pinned Complex.ofRealHom μ P A R C K)
    (o : IsOpen S) (a : S) (hr : 1 ≤ r)
    (g : Continuous (Function.uncurry G)) (nz : G a a ≠ 0)
    (law : ∀ x y : S, x < y → P x y = (y.val-x.val)^((r+2)*(r+1)+r) * G x y) : False := by
  let t (i : Fin 5) : ℝ := (i.val : ℝ) + 1
  have ht : Function.Injective t := by
    intro i j e
    apply Fin.ext
    exact_mod_cast (add_right_cancel e : (i.val : ℝ) = j.val)
  have hp (i) : 0 < t i := by unfold t; positivity
  let z (ε : ℝ) : Fin 5 ⊕ Fin 5 → S :=
    Sum.elim (fun i => probe a (-t i) ε) (fun j => probe a (t j)⁻¹ ε)
  have width (i j : Fin 5) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      z ε (.inl i) < z ε (.inr j) ∧
      (z ε (.inr j)).val - (z ε (.inl i)).val = ε*(t i + (t j)⁻¹) := by
    filter_upwards [probe_eq o a (-t i),probe_eq o a (t j)⁻¹,self_mem_nhdsWithin] with ε l u e
    have d : 0 < ε := e
    have b : (z ε (.inr j)).val - (z ε (.inl i)).val = ε*(t i + (t j)⁻¹) := by
      simp only [z,Sum.elim_inl,Sum.elim_inr,l,u]
      ring
    refine ⟨?_,b⟩
    change (z ε (.inl i)).val < (z ε (.inr j)).val
    rw [← sub_pos,b]
    exact mul_pos d (add_pos (hp i) (inv_pos.mpr (hp j)))
  let s := (r+2)*(r+1)+r
  apply h.no_gap (rectangle_open S) (rectangle_continuous s g law) z
    (eventually_all.mpr fun i => eventually_all.mpr fun j => (width i j).mono fun _ q => q.1)
    (fun ε => (ε^s)⁻¹) ht hp hr nz
  intro i j
  have lim : Tendsto (fun ε => G (z ε (.inl i)) (z ε (.inr j))) (𝓝[>] (0 : ℝ)) (𝓝 (G a a)) :=
    g.continuousAt.tendsto.comp ((probe_tendsto o a (-t i)).prodMk_nhds (probe_tendsto o a (t j)⁻¹))
  apply (lim.mul_const ((t i + (t j)⁻¹)^s)).congr'
  filter_upwards [width i j,self_mem_nhdsWithin] with ε q he
  have ne : ε^s ≠ 0 := pow_ne_zero _ (show 0 < ε from he).ne'
  rw [law _ _ q.1,q.2,mul_pow]
  change _ * _ = (ε^s)⁻¹ * (ε^s * _ * _)
  rw [mul_assoc (ε^s),inv_mul_cancel_left₀ ne,mul_comm]

#print axioms Pinned.no_collision
end Extraction

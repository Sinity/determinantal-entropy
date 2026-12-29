import ConeShift
import GapRealization

/-!
# Propagation by a positive combination of earlier powers

Apply the certificate at an arbitrary offset, keeping its common
denominator on the left. A single initial panel suffices.
-/

noncomputable section
namespace HardCoreTransfer

open ConeShift

variable {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℝ V] {ι : Type*}

/-- A denominator-cleared operator recurrence of order k. -/
structure PowerShift (X : E →ₗ[ℝ] E) (k : ℕ) where
  d : ℝ
  terms : List (ℕ × ℝ)
  pos : 0 < d
  bounds : ∀ t ∈ terms, t.1 < k ∧ 0 ≤ t.2
  identity : ∀ x, d • ((X^[k]) x) = mix (fun j => ((X^[j]) x)) terms

namespace PowerShift

variable {X : E →ₗ[ℝ] E} {U : V →ₗ[ℝ] E} {Q : E →ₗ[ℝ] V} {k : ℕ}

theorem recurrence (h : PowerShift X k) (U : V →ₗ[ℝ] E) (Q : E →ₗ[ℝ] V)
    (n : ℕ) (v : V) :
    h.d • P X U Q (n + k) v = mix (fun j => P X U Q (n + j) v) h.terms := by
  have eq := congrArg Q (h.identity ((X^[n]) (U v)))
  have offset (j : ℕ) : (X^[j]) ((X^[n]) (U v)) = (X^[n + j]) (U v) := by
    rw [← Function.iterate_add_apply, Nat.add_comm j n]
  simpa only [P, map_smul, map_mix, offset] using eq

theorem tail (h : PowerShift X k) {K : Set V} (hK : IsCone K) (v : V)
    (hp : ∀ n < k, P X U Q n v ∈ K) (n : ℕ) : P X U Q n v ∈ K := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < k
    · exact hp n hn
    rw [show n = n - k + k by omega]
    apply hK.unscale h.pos
    rw [h.recurrence]
    apply hK.mix_mem
    intro t ht
    obtain ⟨hj, ha⟩ := h.bounds t ht
    exact ⟨ih _ (by omega), ha⟩

/-- Only powers 1 through k−1 require tests on generators. The reset
identity supplies the image at zero. -/
theorem preserves (h : PowerShift X k) {r : ι → V} (h0 : ∀ v, Q (U v) = 0)
    (hp : ∀ n, 0 < n → n < k → ∀ i, P X U Q n (r i) ∈ span r)
    (n : ℕ) (v : V) (hv : v ∈ span r) : P X U Q n v ∈ span r := by
  apply hv _ ((((span_cone r).preimage Q).iterate X n).preimage U)
  intro i
  apply h.tail (U := U) (Q := Q) (span_cone r) (r i) _ n
  intro j hj
  cases j with
  | zero =>
    change Q (U (r i)) ∈ span r
    rw [h0]
    exact (span_cone r).zero
  | succ j => exact hp _ (Nat.succ_pos j) hj i

/-- With X = S B and Q = S R the panel consists of S^(n+1) times
the desired return maps. Remove this positive factor after induction. -/
theorem scaled_preserves (h : PowerShift X k) (m : Gap.Model E V)
    {r : ι → V} {S : ℝ} (hS : 0 < S)
    (hX : ∀ x, X x = S • m.B x) (hQ : ∀ x, Q x = S • m.R x)
    (hp : ∀ n, 0 < n → n < k → ∀ i, P X m.U Q n (r i) ∈ span r)
    (n : ℕ) (v : V) (hv : v ∈ span r) : m.R ((m.B^[n]) (m.U v)) ∈ span r := by
  have h0 (u : V) : Q (m.U u) = 0 := by rw [hQ, m.RU, smul_zero]
  have hm := h.preserves h0 hp n v hv
  rw [scaled_P hX hQ] at hm
  exact (span_cone r).unscale (pow_pos hS _) hm

end PowerShift
end HardCoreTransfer

import LongRunVariance.Prefix

noncomputable section
namespace LongRunVariance.Symbol
open Finset
variable {n : ℕ}

def compatible (s : Fin (n+1) → ℤ) :=
  {v : Fin (n+1) → ℤ // height v (Fin.last n) = s (Fin.last n)}

def forced (s v : Fin (n+1) → ℤ) (i : Fin n) :=
  s i.castSucc - height v i.castSucc

lemma last_code (v : Fin (n+1) → ℤ) (y : Fin n → ℤ) :
    code (v,y) (Fin.last n) = height v (Fin.last n) := by
  simp [code,extendEdge]

lemma forced_code (s : Fin (n+1) → ℤ) (v : compatible s) :
    code (v.val,forced s v.val) = s := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [last_code]; exact v.property
  · simp [code,extendEdge,forced]

def pathEquiv (s : Fin (n+1) → ℤ) : (code ⁻¹' {s}) ≃ compatible s where
  toFun z := ⟨z.val.1,by
    rw [← last_code _ z.val.2]
    exact congrFun (show code z.val = s from z.property) _⟩
  invFun v := ⟨(v.val,forced s v.val),forced_code s v⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    funext j
    change s j.castSucc - height z.val.1 j.castSucc = z.val.2 j
    have he := congrFun (show code z.val = s from z.property) j.castSucc
    rw [← he]
    simp [code,extendEdge]
  right_inv _ := rfl

/-- Formula (mass) in half-integer coordinates. Integer heights are
obtained by subtracting one half for every step already taken. -/
def pathMass (q p : ℤ → ℝ) (s : Fin (n+1) → ℤ) :=
  ∑' v : compatible s, (∏ i, q (v.val i)) *
    ∏ j : Fin n, p (s j.castSucc - height v.val j.castSucc)

theorem mass_identity (q p : ℤ → ℝ) (s : Fin (n+1) → ℤ) :
    fiberMass (pathWeight q p) code s = pathMass q p s :=
  (pathEquiv s).symm.tsum_eq (fun z => pathWeight q p z.val) |>.symm

theorem internal_of_path (B : Symbol) {q p : ℤ → ℝ}
    (hq : HasSum q 1) (hp : HasSum p 1) (tq : transforms q step B.q)
    (tp : transforms p (fun k : ℤ => (k:ℝ)) B.p)
    (pos : ∀ s : Fin (n+1) → ℤ, 0 ≤ pathMass q p s) : B.Internal n :=
  B.internal_of_mass hq hp tq tp code decode decode_code
    (fun s => (mass_identity q p s).symm ▸ pos s)

#print axioms mass_identity
#print axioms internal_of_path
end LongRunVariance.Symbol

namespace LongRunVariance.Symbol
open MeasureTheory

lemma edge_of_mass (B : Symbol) {p : ℤ → ℝ} (hp : HasSum p 1) (pos : ∀ i, 0 ≤ p i)
    (tp : transforms p (fun k : ℤ => (k:ℝ)) B.p) : B.Edge := by
  refine ⟨Measure.sum (fun i => ENNReal.ofReal (p i) • Measure.dirac (i:ℝ)),
    hp.isProbabilityMeasure_sum_dirac pos,?_⟩
  intro L
  rw [charFunDual_apply,integral_sum_dirac (by simp),← (tp (L 1)).tsum_eq]
  apply tsum_congr
  intro i
  have e : L (i:ℝ) = (i:ℝ) * L 1 := by
    simpa using L.map_smul (i:ℝ) (1:ℝ)
  rw [e,ENNReal.toReal_ofReal (pos i)]

theorem positive_of_mass (B : Symbol) {q p : ℤ → ℝ} {n : ℕ}
    (hq : HasSum q 1) (hp : HasSum p 1) (ep : ∀ i, 0 ≤ p i)
    (tq : transforms q step B.q) (tp : transforms p (fun k : ℤ => (k:ℝ)) B.p)
    (pos : ∀ s : Fin (n+1) → ℤ, 0 ≤ pathMass q p s) : B.Positive :=
  B.positive_of_path (B.internal_of_path hq hp tq tp pos) (B.edge_of_mass hp ep tp)

#print axioms positive_of_mass
end LongRunVariance.Symbol

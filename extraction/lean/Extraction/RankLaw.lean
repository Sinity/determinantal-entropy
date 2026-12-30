import Extraction.GapLaw
import Extraction.Mirror

noncomputable section
namespace Extraction
open MeasureTheory List Matrix
open scoped Classical

/-- A rank is either fixed at a selected location or integrated in one of
two groups of omitted coordinates. All labels are used exactly once. -/
inductive Rank (p q : ℕ) where
  | fixed : ℝ → Rank p q
  | first : Fin p → Rank p q
  | second : Fin q → Rank p q

namespace Rank
variable {p q : ℕ}

def kept : Rank p q → Bool
  | fixed _ => true
  | _ => false

def value (u : Tuple p) (z : Tuple q) : Rank p q → ℝ
  | fixed t => t
  | first i => u i
  | second i => z i

def labels {m : ℕ} (a : Tuple m) (p q : ℕ) : List (Rank p q) :=
  (ofFn a).map fixed ++ (ofFn first ++ ofFn second)

end Rank

def listOrdered (w : ℝ → ℝ) (v : List ℝ) := ordered w v.get

lemma ordered_list (w : ℝ → ℝ) {m : ℕ} (v : Tuple m) :
    listOrdered w (ofFn v) = ordered w v := by
  have g : StrictMono (ofFn v).get ↔ StrictMono v := by
    change (∀ ⦃i j⦄, i < j → (ofFn v).get i < (ofFn v).get j) ↔
      (∀ ⦃i j⦄, i < j → v i < v j)
    rw [← pairwise_ofFn,ofFn_get,pairwise_ofFn]
  have e : density w (ofFn v).get = density w v := density_list w (by rw [ofFn_get])
  unfold listOrdered ordered
  by_cases h : StrictMono v
  · rw [if_pos (g.mpr h),if_pos h,e]
  rw [if_neg (mt g.mp h),if_neg h]

/-- On a sorted chamber the top factorial density is the ordered density
integrated over the omitted ranks. The two sets of integration labels can
be chosen freely. Feasibility needs only one weakly ordered completion. -/
def TopLaw (I : List Bool) (ρ : ∀ n, Tuple n → ℝ) (w : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ {m p q : ℕ} (a : Tuple m) (L : List (Rank p q)),
    L.Perm (Rank.labels a p q) → L.map Rank.kept = I →
    (∃ (u : Tuple p) (z : Tuple q), (L.map (Rank.value u z)).Pairwise (· ≤ ·)) →
    ρ m a = c * ∫ u : Tuple p, ∫ z : Tuple q, listOrdered w (L.map (Rank.value u z))

/-- The standard fixed-size factorial identities, with symmetric versions
of the densities and the selected top marginal. -/
structure RankLaw (I : List Bool) (ρ : ∀ n, Tuple n → ℝ) (w : ℝ → ℝ) (c : ℝ) : Prop where
  empty : ∀ x, ρ 0 x = 1
  nonneg : ∀ j x, 0 ≤ ρ j x
  measurable : ∀ j, Measurable (ρ j)
  finite : ∀ j, Integrable (ρ j)
  above : ∀ j, I.count true < j → ∀ᵐ a ∂volume, ρ j a = 0
  symm : ∀ j (a b : Tuple j), (ofFn a).Perm (ofFn b) → ρ j a = ρ j b
  contract : ∀ j, j < I.count true → ∀ᵐ a ∂volume,
    (∫ x : ℝ, ρ (j+1) (Fin.cons x a)) = ((I.count true : ℝ) - j) * ρ j a
  top : TopLaw I ρ w c

#print axioms ordered_list
end Extraction

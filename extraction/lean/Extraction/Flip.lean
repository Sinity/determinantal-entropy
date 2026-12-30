import Extraction.BlockLaw

noncomputable section
namespace Extraction
open MeasureTheory List Matrix
variable {n m l u : ℕ}

def flipRank (a : Tuple n) : Tuple n := fun i => -a (Fin.rev i)

lemma flip_list (a : Tuple n) : ofFn (flipRank a) = (ofFn (-a)).reverse := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp [flipRank,Fin.rev,List.getElem_reverse]
  congr 1
  apply Fin.ext
  simp only
  omega

lemma flip_strict (a : Tuple n) : StrictMono (flipRank a) ↔ StrictMono a := by
  constructor
  · intro h i j g
    simpa [flipRank] using h (Fin.rev_strictAnti g)
  · intro h i j g
    exact neg_lt_neg (h (Fin.rev_strictAnti g))

lemma density_neg (w : ℝ → ℝ) (a : Tuple n) :
    density w (-a) = density (fun x => w (-x)) a := by
  simp only [density,det_vandermonde,Pi.neg_apply,← Finset.prod_pow,neg_sub_neg]
  congr 1
  exact Finset.prod_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ => sub_sq_comm _ _

lemma neg_append (a : Tuple m) (b : Tuple n) :
    -Fin.append a b = Fin.append (-a) (-b) := by
  funext i
  induction i using Fin.addCases <;> simp

lemma sandwich_flip (a : Tuple m) (z : Tuple l × Tuple u) :
    ofFn (sandwich (flipRank a) (flipRank z.2,flipRank z.1)) =
      ofFn (flipRank (sandwich a z)) := by
  simp only [sandwich,ofFn_fin_append,flip_list,neg_append,reverse_append,append_assoc]

lemma ordered_flip (w : ℝ → ℝ) (a : Tuple m) (z : Tuple l × Tuple u) :
    ordered w (sandwich (flipRank a) (flipRank z.2,flipRank z.1)) =
      ordered (fun x => w (-x)) (sandwich a z) := by
  have g : ∀ {i j : ℕ} (a : Tuple i) (b : Tuple j), ofFn a = ofFn b → (StrictMono a ↔ StrictMono b) := by
    intro i j a b h
    change (∀ ⦃x y⦄, x < y → a x < a y) ↔ (∀ ⦃x y⦄, x < y → b x < b y)
    rw [← List.pairwise_ofFn,← List.pairwise_ofFn,h]
  have e := (g _ _ (sandwich_flip a z)).trans (flip_strict _)
  unfold ordered
  by_cases h : StrictMono (sandwich a z)
  · rw [if_pos (e.mpr h),if_pos h,← density_neg]
    exact density_list w (by rw [sandwich_flip,flip_list]; exact reverse_perm _)
  · rw [if_neg (mt e.mp h),if_neg h]

#print axioms ordered_flip
end Extraction

import Extraction.Ordered
import Extraction.ChamberLists
import Extraction.BlockScalar

noncomputable section
namespace Extraction
open MeasureTheory List
variable {k l u m : ℕ}

def sandwich (v : Tuple m) (z : Tuple l × Tuple u) : Tuple (l+m+u) :=
  Fin.append (Fin.append z.1 v) z.2

lemma sandwich_density (w : ℝ → ℝ) (a : Tuple k) (x y : ℝ) (z : Tuple l × Tuple u) :
    density w (sandwich (joinRanks a ![x,y]) z) = density w (tailTuple a x y z) := by
  apply density_list
  simp only [sandwich,join_append,tailTuple,ofFn_fin_append,two_list,ofFn_cons]
  have h : List.Perm (ofFn z.1 ++ (ofFn a ++ [x,y])) (([x,y] ++ ofFn a) ++ ofFn z.1) :=
    perm_append_comm.trans (perm_append_comm.append_right _)
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using h.append_right (ofFn z.2)

lemma sandwich_order {a : Tuple k} {x y : ℝ} (ha : StrictMono a) (b : ∀ i, a i < x)
    (hy : x < y) (z : Tuple l × Tuple u) :
    StrictMono (sandwich (joinRanks a ![x,y]) z) ↔ z.1 ∈ lowerSet l a x ∧ z.2 ∈ upperSet u y := by
  rw [sandwich,join_append,increasing_append,increasing_append,increasing_append,increasing_two]
  constructor
  · rintro ⟨⟨d,_,e⟩,f,g⟩
    refine ⟨⟨d,fun i => ?_,fun i j => ?_⟩,f,fun j => ?_⟩
    · simpa using e i (Fin.natAdd k (0 : Fin 2))
    · simpa using e i (Fin.castAdd 2 j)
    · simpa using g (Fin.natAdd l (Fin.natAdd k (1 : Fin 2))) j
  · rintro ⟨⟨d,e,f⟩,g,r⟩
    refine ⟨⟨d,⟨ha,hy,?_⟩,?_⟩,g,?_⟩
    · intro i j
      fin_cases j
      · exact b i
      · exact (b i).trans hy
    · intro i
      refine append_all (P := fun t => z.1 i < t) (f i) ?_
      intro j
      fin_cases j
      · exact e i
      · exact (e i).trans hy
    · intro i j
      refine append_all (P := fun t => t < z.2 j) (fun q => ((e q).trans hy).trans (r j))
        (append_all (P := fun t => t < z.2 j) (fun q => ((b q).trans hy).trans (r j)) ?_) i
      intro q
      fin_cases q
      · exact hy.trans (r j)
      · exact r j

def blockMarginal (l u : ℕ) (w : ℝ → ℝ) (v : Tuple m) :=
  ∫ z : Tuple l × Tuple u, ordered w (sandwich v z) ∂volume.prod volume

lemma block_formula (w : ℝ → ℝ) (c : ℝ) {a : Tuple k} {x y : ℝ}
    (ha : StrictMono a) (b : ∀ i, a i < x) (hy : x < y) :
    c * blockMarginal l u w (joinRanks a ![x,y]) =
      ∫ z : Tuple l × Tuple u, tailModel w c a x y z ∂volume.prod volume := by
  rw [blockMarginal,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [ordered,sandwich_density,tailModel]
  by_cases q : z.1 ∈ lowerSet l a x ∧ z.2 ∈ upperSet u y
  · rw [if_pos ((sandwich_order ha b hy z).mpr q),if_pos q]
  · rw [if_neg (mt (sandwich_order ha b hy z).mp q),if_neg q,mul_zero]

theorem block_above {ρ : ∀ n, Tuple n → ℝ} (h : LastTwo ρ k)
    {J : Set ℝ} [J.OrdConnected] (o : IsOpen J) (p : J.Nonempty)
    (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t) (hp : ∀ t ∈ J, 0 < w t)
    {c : ℝ} (hc : 0 < c) (l : ℕ) (hu : 0 < u)
    (moment : ∀ i ≤ 2*(tailSize k l u-1), Integrable (fun z : ℝ => z^i * w z))
    (top : ∀ v ∈ pack (k+2) J, ρ (k+2) v = c * blockMarginal l u w v) : ¬ Scalar ρ := by
  apply scalar_block_impossible h o p w hw hp hc l hu moment
  intro a ha x hx y hy b g
  rw [lastPair,top _ ?_,block_formula w c ha.1 b g]
  rw [join_append]
  refine ⟨increasing_append.mpr ⟨ha.1,(increasing_two _ _).mpr g,?_⟩,
    append_all (P := fun t => t ∈ J) ha.2 ?_⟩
  · intro i j
    fin_cases j
    · exact b i
    · exact (b i).trans g
  · intro j
    fin_cases j
    · exact hx
    · exact hy

#print axioms block_formula
#print axioms block_above
end Extraction

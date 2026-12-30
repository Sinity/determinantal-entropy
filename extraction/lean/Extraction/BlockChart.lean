import Extraction.RankCases

noncomputable section
namespace Extraction
open MeasureTheory List Rank
variable {k m l u : ℕ} {ρ : ∀ n, Tuple n → ℝ} {w : ℝ → ℝ} {c : ℝ}

lemma split_last (v : Tuple (k+2)) :
    ∃ (a : Tuple k) (x y : ℝ), v = joinRanks a ![x,y] := by
  let b := v ∘ Fin.natAdd k
  refine ⟨v ∘ Fin.castAdd 2,b 0,b 1,?_⟩
  have g : ![b 0,b 1] = b := by funext i; fin_cases i <;> rfl
  rw [g,join_append]
  funext i
  induction i using Fin.addCases <;> simp [b]

lemma sandwich_integrable (w : ℝ → ℝ) (v : Tuple (k+2)) (h : StrictMono v)
    (moment : ∀ i ≤ 2*(tailSize k l u-1), Integrable (fun z : ℝ => z^i * w z)) :
    Integrable (fun z : Tuple l × Tuple u => ordered w (sandwich v z)) (volume.prod volume) := by
  obtain ⟨a,x,y,rfl⟩ := split_last v
  rw [join_append,increasing_append,increasing_two] at h
  have b (i) : a i < x := h.2.2 i 0
  apply (tail_integrable w 1 a x y moment).congr
  filter_upwards with z
  rw [tailModel,ordered,sandwich_density,one_mul]
  have g := sandwich_order h.1 b h.2.1 z
  by_cases q : z.1 ∈ lowerSet l a x ∧ z.2 ∈ upperSet u y
  · rw [if_pos q,if_pos (g.mpr q)]
  rw [if_neg q,if_neg (mt g.mp q)]

lemma fill_block (l u : ℕ) (v : Tuple (k+2)) (h : StrictMono v) :
    ∃ (x : Tuple l) (y : Tuple u), StrictMono (sandwich v (x,y)) := by
  let b := v 0
  let t := v (Fin.last (k+1))
  obtain ⟨x,hx,bx⟩ := pack_nonempty l (isOpen_Iio (a := b)) (exists_lt b)
  obtain ⟨y,hy,ty⟩ := pack_nonempty u (isOpen_Ioi (a := t)) (exists_gt t)
  have f (i j) : x i < v j := lt_of_lt_of_le (bx i) (h.monotone (Fin.zero_le j))
  have g (i j) : v i < y j := lt_of_le_of_lt (h.monotone (Fin.le_last i)) (ty j)
  refine ⟨x,y,increasing_append.mpr ⟨increasing_append.mpr ⟨hx,h,f⟩,hy,?_⟩⟩
  intro i j
  exact append_all (P := fun r => r < y j) (fun q => (f q 0).trans (g 0 j)) (fun q => g q j) i

def segment (l m u : ℕ) := replicate l false ++ replicate m true ++ replicate u false

theorem block_top (h : TopLaw (segment l (k+2) u) ρ w c) (v : Tuple (k+2)) (hv : StrictMono v)
    (moment : ∀ i ≤ 2*(tailSize k l u-1), Integrable (fun z : ℝ => z^i * w z)) :
    ρ (k+2) v = c * blockMarginal l u w v := by
  let L : List (Rank l u) := ofFn first ++ (ofFn v).map fixed ++ ofFn second
  have lab : L.Perm (labels v l u) := by
    unfold L labels
    rw [← List.append_assoc]
    exact perm_append_comm.append_right _
  have mask : L.map kept = segment l (k+2) u := by
    simp [L,-List.ofFn_succ,segment,List.map_map,Function.comp_def,kept,ofFn_const]
  have val (x : Tuple l) (y : Tuple u) : L.map (value x y) = ofFn (sandwich v (x,y)) := by
    simp [L,-List.ofFn_succ,sandwich,ofFn_fin_append,List.map_map,Function.comp_def,value]
  obtain ⟨x,y,g⟩ := fill_block l u v hv
  rw [h v L lab mask ⟨x,y,by rw [val]; exact g.monotone.sortedLE_ofFn.pairwise⟩,
    blockMarginal,integral_prod _ (sandwich_integrable w v hv moment)]
  simp_rw [val,ordered_list]

#print axioms block_top
end Extraction

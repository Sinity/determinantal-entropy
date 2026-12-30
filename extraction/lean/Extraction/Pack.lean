import Extraction.TailSets

noncomputable section
namespace Extraction
open Set MeasureTheory

def pack (n : ℕ) (S : Set ℝ) := {z : Tuple n | StrictMono z ∧ ∀ i, z i ∈ S}

lemma pack_open (n : ℕ) {S : Set ℝ} (h : IsOpen S) : IsOpen (pack n S) := by
  rw [show pack n S = {z : Tuple n | StrictMono z} ∩ ⋂ i, (fun z : Tuple n => z i) ⁻¹' S by
    ext; simp [pack]]
  exact (tuple_order_open n).inter (isOpen_iInter_of_finite fun i => h.preimage (continuous_apply i))

lemma open_no_max {S : Set ℝ} (h : IsOpen S) : NoMaxOrder S := by
  refine ⟨fun a => ?_⟩
  obtain ⟨l,r,⟨hl,hr⟩,g⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.mem_nhds a.property)
  obtain ⟨b,hb,hb'⟩ := exists_between hr
  exact ⟨⟨b,g ⟨hl.trans hb,hb'⟩⟩,hb⟩

lemma pack_nonempty (n : ℕ) {S : Set ℝ} (h : IsOpen S) (p : S.Nonempty) :
    (pack n S).Nonempty := by
  letI := open_no_max h
  obtain ⟨x,hx,_⟩ := Nat.exists_strictMono' (⟨p.choose,p.choose_spec⟩ : S)
  exact ⟨fun i => (x i.val).val,fun _ _ h => hx h,fun _ => Subtype.property _⟩

def belowAnchors {k : ℕ} (J : Set ℝ) (a : Tuple k) (y : ℝ) :=
  J ∩ Iio y ∩ ⋂ i, Iio (a i)

lemma below_open {k : ℕ} {J : Set ℝ} (o : IsOpen J) (a : Tuple k) (y : ℝ) :
    IsOpen (belowAnchors J a y) :=
  (o.inter isOpen_Iio).inter (isOpen_iInter_of_finite fun _ => isOpen_Iio)

lemma below_nonempty {k : ℕ} {J : Set ℝ} (o : IsOpen J) {a : Tuple k} {y : ℝ}
    (ha : ∀ i, a i ∈ J) (hy : y ∈ J) : (belowAnchors J a y).Nonempty := by
  let s := insert y (Finset.univ.image a)
  have p : s.Nonempty := ⟨y,Finset.mem_insert_self _ _⟩
  have b : s.min' p ∈ J := by
    rcases Finset.mem_insert.mp (s.min'_mem p) with e|g
    · rwa [e]
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp g
    rw [← e]
    exact ha i
  obtain ⟨l,r,⟨hl,hr⟩,g⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds b)
  obtain ⟨z,hz,hz'⟩ := exists_between hl
  have d (v : ℝ) (hv : v ∈ s) := hz'.trans_le (s.min'_le v hv)
  exact ⟨z,⟨g ⟨hz,hz'.trans hr⟩,d y (Finset.mem_insert_self _ _)⟩,
    mem_iInter.mpr fun i => d _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩

#print axioms pack_nonempty
#print axioms below_nonempty
end Extraction

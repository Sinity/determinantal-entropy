import LongRunVariance.Extension
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! The construction needs positivity only to realize each finite symbol
by a probability measure. All relations between the output laws follow
from the product formula. -/
noncomputable section
namespace LongRunVariance
open MeasureTheory Finset
open scoped Classical

structure Symbol where
  q : ℝ → ℂ
  p : ℝ → ℂ
  q0 : q 0 = 1
  p0 : p 0 = 1
  qneg : ∀ t, q (-t) = q t
  pneg : ∀ t, p (-t) = p t

namespace Symbol
variable {I J : Type} [Fintype I] [Fintype J] (B : Symbol)

def sites (s : I → ℤ) := univ.image s ∪ univ.image (fun i => s i - 1)

def atSite (s : I → ℤ) (k : ℤ) : I → ℝ := fun i => if s i = k then 1 else 0

def factor (s : I → ℤ) (L : StrongDual ℝ (I → ℝ)) (k : ℤ) :=
  B.q (L (atSite s k)) * B.p (L (atSite s k) - L (atSite s (k+1)))

lemma inactive (s : I → ℤ) (k : ℤ) (h : k ∉ sites s) :
    atSite s k = 0 ∧ atSite s (k+1) = 0 := by
  constructor
  · funext i
    exact if_neg (fun e => h (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,e⟩)))
  · funext i
    exact if_neg (fun e => h (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,by omega⟩)))

lemma trivial_factor (s : I → ℤ) (L : StrongDual ℝ (I → ℝ)) {k : ℤ}
    (h : k ∉ sites s) : B.factor s L k = 1 := by
  simp [factor,(inactive s k h).1,(inactive s k h).2,B.q0,B.p0]

def Realizes (s : I → ℤ) (μ : Measure (I → ℝ)) :=
  ∀ L : StrongDual ℝ (I → ℝ), charFunDual μ L = ∏ k ∈ sites s, B.factor s L k

lemma enlarge {s : I → ℤ} {μ : Measure (I → ℝ)} (h : B.Realizes s μ)
    (L : StrongDual ℝ (I → ℝ)) {T : Finset ℤ} (sub : sites s ⊆ T) :
    charFunDual μ L = ∏ k ∈ T, B.factor s L k := by
  rw [h L]
  exact prod_subset sub fun k _ hk => B.trivial_factor s L hk

def pull (e : J → I) : (I → ℝ) →L[ℝ] (J → ℝ) :=
  .pi fun j => .proj (e j)

lemma restrict {s : I → ℤ} {μ : Measure (I → ℝ)} (h : B.Realizes s μ)
    (e : J → I) : B.Realizes (s ∘ e) (μ.map (fun x => x ∘ e)) := by
  intro L
  change charFunDual (μ.map (pull e)) L = _
  rw [charFunDual_map,h]
  symm
  have sub : sites (s ∘ e) ⊆ sites s := by
    intro k hk
    rcases mem_union.mp hk with a|a
    · obtain ⟨i,_,rfl⟩ := mem_image.mp a
      exact mem_union_left _ (mem_image_of_mem s (mem_univ (e i)))
    · obtain ⟨i,_,rfl⟩ := mem_image.mp a
      exact mem_union_right _ (mem_image_of_mem (fun j => s j - 1) (mem_univ (e i)))
  exact prod_subset (f := B.factor (s ∘ e) L) sub fun k _ hk =>
    B.trivial_factor _ _ hk

lemma shift {s : I → ℤ} {μ : Measure (I → ℝ)} (h : B.Realizes s μ) (k : ℤ) :
    B.Realizes (fun i => s i + k) μ := by
  intro L
  rw [h L]
  apply prod_bij' (fun j _ => j+k) (fun j _ => j-k)
  · intro j hj
    simp only [sites,mem_union,mem_image,mem_univ,true_and] at *
    rcases hj with ⟨i,hi⟩|⟨i,hi⟩
    · exact Or.inl ⟨i,by omega⟩
    · exact Or.inr ⟨i,by omega⟩
  · intro j hj
    simp only [sites,mem_union,mem_image,mem_univ,true_and] at *
    rcases hj with ⟨i,hi⟩|⟨i,hi⟩
    · exact Or.inl ⟨i,by omega⟩
    · exact Or.inr ⟨i,by omega⟩
  · intros; omega
  · intros; omega
  · intro j _
    have a (b : ℤ) : atSite (fun i => s i + k) (b+k) = atSite s b := by
      funext i; simp [atSite]
    unfold factor
    rw [show j+k+1 = j+1+k by omega,a,a]

lemma flip {s : I → ℤ} {μ : Measure (I → ℝ)} (h : B.Realizes s μ) :
    B.Realizes s (μ.map (fun x i => -x i)) := by
  intro L
  change charFunDual (μ.map (-(ContinuousLinearMap.id ℝ (I → ℝ)))) L = _
  rw [charFunDual_map,h]
  apply prod_congr rfl
  intro k _
  simp [factor,B.qneg]
  left
  rw [show -L (atSite s k) + L (atSite s (k+1)) = -(L (atSite s k) - L (atSite s (k+1))) by ring,B.pneg]

def splitMap : (I ⊕ J → ℝ) →L[ℝ] (I → ℝ) × (J → ℝ) :=
  (pull Sum.inl).prod (pull Sum.inr)

lemma apart (s : I → ℤ) (t : J → ℤ) (sep : ∀ i j, 1 < |s i - t j|) :
    Disjoint (sites s) (sites t) := by
  rw [disjoint_left]
  intro k hk ht
  simp only [sites,mem_union,mem_image,mem_univ,true_and] at hk ht
  rcases hk with ⟨i,hi⟩|⟨i,hi⟩ <;> rcases ht with ⟨j,hj⟩|⟨j,hj⟩ <;>
    have h := sep i j <;> rw [lt_abs] at h <;> omega

lemma separated {s : I → ℤ} {t : J → ℤ} (sep : ∀ i j, 1 < |s i - t j|)
    {μ : Measure (I → ℝ)} {ν : Measure (J → ℝ)} {ξ : Measure (I ⊕ J → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ]
    (hs : B.Realizes s μ) (ht : B.Realizes t ν) (hu : B.Realizes (Sum.elim s t) ξ) :
    ξ.map (fun x => (x ∘ Sum.inl,x ∘ Sum.inr)) = μ.prod ν := by
  change ξ.map splitMap = _
  apply charFunDual_eq_prod_iff.mp
  intro L
  have sub : sites (Sum.elim s t) ⊆ sites s ∪ sites t := by
    intro k hk
    simp only [sites,mem_union,mem_image,mem_univ,true_and] at hk ⊢
    rcases hk with ⟨i,hi⟩|⟨i,hi⟩ <;> cases i with
    | inl i => exact Or.inl (by first | exact Or.inl ⟨i,hi⟩ | exact Or.inr ⟨i,hi⟩)
    | inr j => exact Or.inr (by first | exact Or.inl ⟨j,hi⟩ | exact Or.inr ⟨j,hi⟩)
  have dis := apart s t sep
  rw [charFunDual_map,B.enlarge hu _ sub,prod_union dis,hs,ht]
  congr 1
  · apply prod_congr rfl
    intro k hk
    obtain ⟨a,b⟩ := inactive t k (disjoint_left.mp dis hk)
    have E (j : ℤ) : splitMap (atSite (Sum.elim s t) j) = (atSite s j,atSite t j) := rfl
    simp only [factor,ContinuousLinearMap.comp_apply,E,a,b]
    <;> rfl
  · apply prod_congr rfl
    intro k hk
    obtain ⟨a,b⟩ := inactive s k (disjoint_left.mp dis.symm hk)
    have E (j : ℤ) : splitMap (atSite (Sum.elim s t) j) = (atSite s j,atSite t j) := rfl
    simp only [factor,ContinuousLinearMap.comp_apply,E,a,b]
    <;> rfl

def Positive := ∀ {I : Type} [Fintype I] (s : I → ℤ),
  ∃ μ, IsProbabilityMeasure μ ∧ B.Realizes s μ

def windows (h : B.Positive) : Windows where
  law s := (h s).choose
  prob s := (h s).choose_spec.1
  restrict s e := by
    letI := (h s).choose_spec.1
    letI := (h (s ∘ e)).choose_spec.1
    exact Measure.ext_of_charFunDual (funext fun L =>
      (B.restrict (h s).choose_spec.2 e L).trans ((h (s ∘ e)).choose_spec.2 L).symm)
  shift s k := by
    letI := (h s).choose_spec.1
    letI := (h (fun i => s i + k)).choose_spec.1
    exact Measure.ext_of_charFunDual (funext fun L =>
      ((h (fun i => s i + k)).choose_spec.2 L).trans (B.shift (h s).choose_spec.2 k L).symm)
  flip s := by
    letI := (h s).choose_spec.1
    exact Measure.ext_of_charFunDual (funext fun L =>
      (B.flip (h s).choose_spec.2 L).trans ((h s).choose_spec.2 L).symm)
  separated s t sep := by
    letI := (h s).choose_spec.1
    letI := (h t).choose_spec.1
    letI := (h (Sum.elim s t)).choose_spec.1
    exact B.separated sep (h s).choose_spec.2 (h t).choose_spec.2
      (h (Sum.elim s t)).choose_spec.2

#print axioms windows
end Symbol
end LongRunVariance

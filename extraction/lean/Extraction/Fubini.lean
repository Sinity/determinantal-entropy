import Extraction.Sample
import Mathlib.Tactic.Push
import Extraction.Projection

open MeasureTheory Matrix Filter
noncomputable section
namespace Extraction
variable {X F I J : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    [Field F] [Fintype I] [DecidableEq I] [Fintype J]

def minor (K : X → X → F) (x : I → X) := (Matrix.of fun i j => K (x i) (x j)).det

lemma vanish (K : X → X → F)
    (h : ∀ᵐ x ∂Measure.pi (fun _ : I => μ), minor K x = 0) :
    ∀ᵐ y ∂Measure.pi (fun _ : J => μ), ∀ f : I → J, minor K (y ∘ f) = 0 := by
  filter_upwards [simultaneous (J := J) h] with y hy
  intro f
  by_cases hf : Function.Injective f
  · exact hy f hf
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨i,j,e,ne⟩ := hf
  unfold minor
  apply Matrix.det_zero_of_row_eq ne
  funext k
  simp [e]

lemma drop_pivot [NeZero μ] {p : (Unit ⊕ J → X) → Prop}
    (h : ∀ᵐ z ∂Measure.pi (fun _ : Unit ⊕ J => μ), p z) :
    ∀ᵐ y ∂Measure.pi (fun _ : J => μ), ∃ x : X, p (Sum.elim (fun _ => x) y) := by
  have H := (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Unit ⊕ J => μ)).quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae H)] with y hy
  letI : NeZero (Measure.pi (fun _ : Unit => μ)) := by
    constructor
    rw [← Measure.measure_univ_ne_zero,Measure.pi_univ]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _
  obtain ⟨u,hu⟩ := hy.exists
  refine ⟨u (),?_⟩
  have E : Sum.elim (fun _ : Unit => u ()) y =
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ J => X)).symm (u,y) := by
    funext j
    rcases j with ⟨⟩ | j <;> rfl
  rw [E]
  exact hu

lemma point_minor (K : X → X → F) (x : X) (y : J → X) {n : ℕ} (f : Fin n → J) :
    joint (Matrix.of fun _ _ : Unit => K x x) (fun _ j => K x (y j))
      (fun i _ => K (y i) x) (fun i j => K (y i) (y j)) f =
    minor K (Sum.elim (fun _ : Unit => x) (y ∘ f)) := by
  unfold joint minor
  congr 1
  ext i j
  cases i <;> cases j <;> rfl

variable {m : ℕ}

theorem finite_samples [NeZero μ] (ι : ℝ →+* F) (K : X → X → F) (P : X → X → ℝ)
    (diag : ∀ᵐ x ∂μ, K x x ≠ 0)
    (two : ∀ᵐ z ∂Measure.pi (fun _ : Fin 2 => μ),
      ι (P (z 0) (z 1)) = pair K (z 0) (z 1) ∧ pair K (z 0) (z 1) ≠ 0)
    (three : ∀ᵐ x ∂Measure.pi (fun _ : Unit ⊕ Fin 2 => μ), minor K x = 0)
    (four : ∀ᵐ x ∂Measure.pi (fun _ : Unit ⊕ Fin 3 => μ), minor K x = 0) :
    ∀ᵐ y ∂Measure.pi (fun _ : Fin m ⊕ Fin m => μ),
      Sample ι (Matrix.of fun i j => P (y (.inl i)) (y (.inr j))) := by
  let T := Fin m ⊕ Fin m
  let pivotSlot : Unit ⊕ T := .inl ()
  let good := fun z : Unit ⊕ T → X =>
    K (z pivotSlot) (z pivotSlot) ≠ 0 ∧
    (∀ i j, i ≠ j → ι (P (z i) (z j)) = pair K (z i) (z j) ∧ pair K (z i) (z j) ≠ 0) ∧
    (∀ f : Unit ⊕ Fin 2 → Unit ⊕ T, minor K (z ∘ f) = 0) ∧
    (∀ f : Unit ⊕ Fin 3 → Unit ⊕ T, minor K (z ∘ f) = 0)
  have G : ∀ᵐ z ∂Measure.pi (fun _ : Unit ⊕ T => μ), good z := by
    filter_upwards [(Measure.quasiMeasurePreserving_eval (fun _ : Unit ⊕ T => μ)
      pivotSlot).ae diag, simultaneous (J := Unit ⊕ T) two,
      vanish (J := Unit ⊕ T) K three, vanish (J := Unit ⊕ T) K four] with z d r a b
    refine ⟨d, ?_, a, b⟩
    intro i j ne
    refine r ![i,j] ?_
    intro u v e
    fin_cases u <;> fin_cases v
    · rfl
    · exact (ne e).elim
    · exact (ne e.symm).elim
    · rfl
  filter_upwards [drop_pivot G] with y hy
  obtain ⟨x,d,r,a,b⟩ := hy
  refine ⟨Matrix.of fun _ _ : Unit => K x x, fun _ j => K x (y j),
    fun i _ => K (y i) x, fun i j => K (y i) (y j), ?_,?_,?_,?_,?_⟩
  · rw [Matrix.det_unique]
    exact d
  · intro i
    rw [point_minor,minor]
    have hn := (r pivotSlot (.inr i) (by simp [pivotSlot])).2
    let e : Fin 2 ≃ Unit ⊕ Fin 1 :=
      (finSumFinEquiv (m := 1) (n := 1)).symm.trans (Equiv.sumCongr (Equiv.ofUnique _ _) (Equiv.refl _))
    rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
    exact hn
  · intro i j
    rw [point_minor]
    have eq : Sum.elim (fun _ : Unit => x) (y ∘ ![i,j]) =
        Sum.elim (fun _ : Unit => x) y ∘ Sum.map id ![i,j] := by
      funext t
      cases t <;> rfl
    rw [eq]
    exact a (Sum.map id ![i,j])
  · intro i j k
    rw [point_minor]
    have eq : Sum.elim (fun _ : Unit => x) (y ∘ ![i,j,k]) =
        Sum.elim (fun _ : Unit => x) y ∘ Sum.map id ![i,j,k] := by
      funext t
      cases t <;> rfl
    rw [eq]
    exact b (Sum.map id ![i,j,k])
  · intro i j
    exact (r (.inr (.inl i)) (.inr (.inr j)) (by simp)).1

#print axioms finite_samples
end Extraction

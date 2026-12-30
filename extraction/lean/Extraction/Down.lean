import Extraction.TopMass

noncomputable section
namespace Extraction
open MeasureTheory List
variable {m : ℕ}

def contractDown (f : ∀ n, Tuple n → ℝ) : ∀ (l n : ℕ), Tuple n → ℝ
  | 0, n => f n
  | l+1, n => fun a => (∫ x : ℝ, contractDown f l (n+1) (Fin.cons x a)) / (l+1 : ℝ)

lemma down_nonneg (f : ∀ n, Tuple n → ℝ) (hf : ∀ n a, 0 ≤ f n a) (l n : ℕ) (a : Tuple n) :
    0 ≤ contractDown f l n a := by
  induction l generalizing n with
  | zero => exact hf _ _
  | succ l ih =>
    rw [contractDown]
    exact div_nonneg (integral_nonneg fun _ => ih _ _) (by positivity)

lemma down_symm (f : ∀ n, Tuple n → ℝ)
    (hf : ∀ n (a b : Tuple n), (ofFn a).Perm (ofFn b) → f n a = f n b)
    (l n : ℕ) (a b : Tuple n) (h : (ofFn a).Perm (ofFn b)) :
    contractDown f l n a = contractDown f l n b := by
  induction l generalizing n with
  | zero => exact hf _ _ _ h
  | succ l ih =>
    simp only [contractDown]
    apply congrArg (fun y : ℝ => y / (l+1 : ℝ))
    apply integral_congr_ae
    filter_upwards with x
    exact ih _ _ _ (by rw [ofFn_cons,ofFn_cons]; exact h.cons _)

lemma cons_integral (g : Tuple (m+1) → ℝ) (hm : Measurable g) (hi : Integrable g) :
    Measurable (fun a : Tuple m => ∫ x : ℝ, g (Fin.cons x a)) ∧
    Integrable (fun a : Tuple m => ∫ x : ℝ, g (Fin.cons x a)) ∧
    (∫ a : Tuple m, ∫ x : ℝ, g (Fin.cons x a)) = ∫ y, g y := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).symm
  have p : MeasurePreserving e ((volume : Measure ℝ).prod (volume : Measure (Tuple m))) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).symm
  have q (x : ℝ) (a : Tuple m) : (Fin.cons x a : Tuple (m+1)) = e (x,a) := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  simp_rw [q]
  have i := p.integrable_comp_of_integrable hi
  refine ⟨(hm.comp p.measurable).stronglyMeasurable.integral_prod_left'.measurable,
    i.integral_prod_right,?_⟩
  exact (integral_prod_symm _ i).symm.trans (p.integral_comp' g)

theorem down_mass (f : ∀ n, Tuple n → ℝ) (l n : ℕ)
    (hm : Measurable (f (n+l))) (hi : Integrable (f (n+l))) :
    Measurable (contractDown f l n) ∧ Integrable (contractDown f l n) ∧
    (l.factorial : ℝ) * (∫ a, contractDown f l n a) = ∫ a, f (n+l) a := by
  induction l generalizing n with
  | zero => simpa [contractDown] using And.intro hm hi
  | succ l ih =>
    have e : n+l.succ = n+1+l := by omega
    rw [e] at hm hi ⊢
    obtain ⟨m,i,g⟩ := ih (n+1) hm hi
    obtain ⟨cm,ci,cg⟩ := cons_integral _ m i
    rw [contractDown]
    refine ⟨cm.div_const _,ci.div_const _,?_⟩
    rw [integral_div,cg,← g,Nat.factorial_succ]
    push_cast
    field_simp

#print axioms down_mass
end Extraction

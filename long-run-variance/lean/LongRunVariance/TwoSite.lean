import LongRunVariance.Marginal

noncomputable section
namespace LongRunVariance.Symbol
open MeasureTheory Finset
variable (B : Symbol) {μ : Measure (Fin 2 → ℝ)}
def pairSites (i : Fin 2) := (i.val : ℤ)
def first : StrongDual ℝ (Fin 2 → ℝ) := .proj 0
def both : StrongDual ℝ (Fin 2 → ℝ) := first + .proj 1

lemma pair_support : sites pairSites = {-1,0,1} := by
  ext k
  simp [sites,pairSites,Fin.exists_fin_two]
  <;> omega

lemma single_char (h : B.Realizes pairSites μ) (t : ℝ) :
    charFun (μ.map first) t = B.q t * B.p t * B.p t := by
  rw [charFun_map_eq_charFunDual_smul,h,pair_support]
  norm_num [factor,first,atSite,pairSites,B.pneg,B.p0,B.q0]
  <;> ring

lemma pair_char (h : B.Realizes pairSites μ) (t : ℝ) :
    charFun (μ.map both) t = B.q t * B.q t * (B.p t * B.p t) := by
  rw [charFun_map_eq_charFunDual_smul,h,pair_support]
  norm_num [factor,both,first,atSite,pairSites,B.pneg,B.p0,B.q0]
  <;> ring

variable {X Y : Type}
def weights (w : X → ℝ) (u : Y → ℝ) (z : X × Y) := w z.1 * u z.2
def values (x : X → ℝ) (y : Y → ℝ) (z : X × Y) := x z.1 + y z.2

lemma transforms.add {w x : X → ℝ} {u y : Y → ℝ} {f g : ℝ → ℂ}
    (a : transforms w x f) (b : transforms u y g) :
    transforms (weights w u) (values x y) (fun t => f t * g t) := by
  intro t
  have H := complex_pair (a t) (b t)
  convert H using 1
  funext z
  simp only [values,weights,add_mul,Complex.ofReal_add,Complex.exp_add,Complex.real_smul,
    Complex.ofReal_mul]
  ring

structure Centered (w x : X → ℝ) (v : ℝ) : Prop where
  mass : HasSum w 1
  firstMoment : HasSum (fun i => w i * x i) 0
  second : HasSum (fun i => w i * x i ^ 2) v

lemma cross_sum {a b : ℝ} {w : X → ℝ} {u : Y → ℝ} (h : HasSum w a) (g : HasSum u b) :
    HasSum (fun z : X × Y => w z.1 * u z.2) (a*b) :=
  h.mul g (summable_mul_of_summable_norm h.summable.norm g.summable.norm)

lemma Centered.add {w x : X → ℝ} {u y : Y → ℝ} {v p : ℝ}
    (a : Centered w x v) (b : Centered u y p) :
    Centered (weights w u) (values x y) (v+p) := by
  constructor
  · unfold weights
    simpa only [one_mul] using! cross_sum a.mass b.mass
  · have g := (cross_sum a.firstMoment b.mass).add (cross_sum a.mass b.firstMoment)
    convert g using 1
    · funext z; unfold weights values; ring
    · ring
  · have g := ((cross_sum a.second b.mass).add (cross_sum a.mass b.second)).add
      ((cross_sum a.firstMoment b.firstMoment).mul_left 2)
    convert g using 1
    · funext z; unfold weights values; ring
    · ring

#print axioms single_char
#print axioms pair_char
#print axioms Centered.add
end LongRunVariance.Symbol

namespace LongRunVariance.Symbol
open MeasureTheory
variable {X : Type} [Countable X] {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ]
  {w x : X → ℝ} {a : ℝ} {L : StrongDual ℝ (Fin 2 → ℝ)}

theorem projected_moment (hw : Summable w)
    (h : transforms w x (charFun (μ.map L))) (f : ℝ → ℝ) (hf : Measurable f)
    (s : HasSum (fun i => w i * f (x i)) a) :
    Integrable (fun z => f (L z)) μ ∧ (∫ z, f (L z) ∂μ) = a := by
  haveI : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff L.measurable.aemeasurable).mpr inferInstance
  obtain ⟨int,g⟩ := signed_moment hw h f s.summable
  rw [integral_map L.measurable.aemeasurable hf.aestronglyMeasurable] at g
  exact ⟨int.comp_aemeasurable L.measurable.aemeasurable,g.unique s⟩

lemma projected_support (hw : Summable w)
    (h : transforms w x (charFun (μ.map L))) {S : Set ℝ} (hs : MeasurableSet S)
    (hx : ∀ i, x i ∈ S) : ∀ᵐ z ∂μ, L z ∈ S := by
  let f := Sᶜ.indicator (fun _ => (1:ℝ))
  have g : HasSum (fun i => w i * f (x i)) 0 := by
    rw [show (fun i => w i * f (x i)) = fun _ => 0 by funext i; simp [f,hx i]]
    exact hasSum_zero
  obtain ⟨hi,he⟩ := projected_moment hw h f (measurable_const.indicator hs.compl) g
  have pn : 0 ≤ᵐ[μ] fun z => f (L z) :=
    Filter.Eventually.of_forall fun z => by change (0:ℝ) ≤ f (L z); unfold f Set.indicator; split <;> norm_num
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae pn hi).mp he] with z hz
  by_contra hn
  change f (L z) = 0 at hz
  simp [f,hn] at hz

#print axioms projected_moment
#print axioms projected_support
end LongRunVariance.Symbol

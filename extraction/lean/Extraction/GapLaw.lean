import Extraction.GapScalar
import Extraction.GapAnchor

noncomputable section
namespace Extraction
open MeasureTheory Set Matrix
open scoped Classical
variable {k n r m : ℕ}

def inserted (d : ℕ) (w : ℝ → ℝ) (v : Tuple m) (b : Tuple n) :=
  if StrictMono v ∧ Fits d v b then density w (Fin.append v b) else 0

def gapMarginal (d r : ℕ) (w : ℝ → ℝ) (e : Equiv.Perm (Fin (k+n)))
    (a : Tuple k) (x y : ℝ) :=
  ∫ u : Tuple r, ∫ z : Tuple n, inserted d w (innerRanks x y u) (place e a z)

lemma inserted_eq (d : ℕ) (w : ℝ → ℝ) (v : Tuple (r+2)) (b : Tuple n) :
    inserted d w v b = clusterWeight v * outside d w v b := by
  have g : density (fun _ => 1) v = (vandermonde v).det^2 := by simp [density]
  by_cases h : StrictMono v <;> by_cases q : Fits d v b <;>
    simp [inserted,clusterWeight,ordered,outside,h,q,density_join,g]

lemma gap_formula (d r : ℕ) (w : ℝ → ℝ) (e : Equiv.Perm (Fin (k+n)))
    (a : Tuple k) {x y : ℝ} (h : x < y) :
    gapMarginal d r w e a x y = (y-x)^((r+2)*(r+1)+r) *
      gapFactor (outerIntegral (m := r+2) d w e a) x y := by
  rw [← gap_scale _ h,gapMarginal,gapMass]
  simp_rw [inserted_eq,integral_const_mul]
  rfl

def slot (d : ℕ) (b : Tuple n) :=
  ⋂ j, if j.val < d then Ioi (b j) else Iio (b j)

lemma slot_open (d : ℕ) (b : Tuple n) : IsOpen (slot d b) := by
  apply isOpen_iInter_of_finite
  intro j
  split
  · exact isOpen_Ioi
  · exact isOpen_Iio

lemma in_slot (d : ℕ) (a : Tuple m) (b : Tuple n) :
    Fits d a b ↔ StrictMono b ∧ ∀ i, a i ∈ slot d b := by
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [slot,mem_iInter]
  exact forall_congr' fun j => by split <;> rfl

theorem interior_gap {ρ : ∀ n, Tuple n → ℝ} (h : LastTwo ρ k) (hr : 1 ≤ r)
    {J : Set ℝ} [jo : J.OrdConnected] (o : IsOpen J) (p : J.Nonempty)
    (w : ℝ → ℝ) (hw : Measurable w) (hn : ∀ t, 0 ≤ w t)
    (hp : ∀ t ∈ J, 0 < w t) (hc : ∀ t ∈ J, ContinuousAt w t)
    (d : ℕ) (e : Equiv.Perm (Fin (k+n))) {c : ℝ} (cp : 0 < c)
    (moment : ∀ i ≤ 2*((r+2)+(k+n)-1), Integrable (fun z : ℝ => z^i * w z))
    (top : ∀ (a : Tuple k) (z : Tuple n), place e a z ∈ pack (k+n) J →
      ∀ x ∈ J ∩ slot d (place e a z), ∀ y ∈ J ∩ slot d (place e a z), x < y →
      lastPair ρ a x y = c * gapMarginal d r w e a x y) : ¬ Scalar ρ := by
  obtain ⟨t,z,good,tj,hg,fg⟩ := gap_anchors o p e d (r+2)
  apply scalar_gap_impossible h hr good hg
  intro a ag
  obtain ⟨fit,vj⟩ := fg a ag
  let T := J ∩ slot d (place e a z)
  have ht : t ∈ T := ⟨tj,((in_slot _ _ _).mp fit).2 0⟩
  let F : Tuple (r+2) → ℝ := outerIntegral d w e a
  have pos : 0 < F (fun _ => t) :=
    outer_positive d w hw hn o hp e a _ moment (fun _ => tj) z fit vj.2
  have g : ContinuousOn (fun q : ℝ × ℝ => gapFactor F q.1 q.2) (J ×ˢ J) :=
    gap_continuous F (fun v hv => outer_continuous d w hw e a v moment (fun i => hc _ (hv i)))
  refine ⟨T,t,fun x y => c * gapFactor F x y,o.inter (slot_open _ _),ht,
    continuousOn_const.mul (g.mono (fun _ q => ⟨q.1.1,q.2.1⟩)),
    mul_pos cp (gap_diagonal F t pos),?_⟩
  intro x hx y hy xy
  rw [top a z vj x hx y hy xy,gap_formula _ _ _ _ _ xy]
  exact mul_left_comm _ _ _

#print axioms interior_gap
end Extraction

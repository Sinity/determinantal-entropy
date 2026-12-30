import LongRunVariance.SidePlace
import LongRunVariance.ArrivalSum
import LongRunVariance.SlotCounts

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {R N L T : ℝ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}

def view {m : ℕ} (u : ℤ) (f : Fin m → ℝ) : ℕ → ℝ
  | 0 => (u:ℝ)/2
  | k+1 => if h : k < m then f ⟨k,h⟩ else 0

def atHeight (s : Fin (n+1) → ℤ) (y : Label n) (i : Fin (n+1)) :=
  (plateau y.1.val s y.2 i:ℝ)/2

def leftView (s : Fin (n+1) → ℤ) (r : Levels J) (y : Label n) (j : JumpSlot J) :=
  view (beforeLevel J s r j.val) (fun i => atHeight s y (forward j i).val)

def rightView (s : Fin (n+1) → ℤ) (r : Levels J) (y : Label n) (j : JumpSlot J) :=
  view (plateau J s r j.val) (fun i => atHeight s y (prevSlot (reverseOrder j i).val))

def Fits (T : ℝ) (p : Grouping R N L s r) (y : Label n) :=
  ∀ j : JumpSlot J, (p j).1.Realized n T (leftView s r y j) ∧
    (p j).2.Realized n T (rightView s r y j)

def updatedLog (N L : ℝ) (s : Fin (n+1) → ℤ) (y : Label n) (i : Fin (n+1)) :=
  logEdge N L (datum s i) (atHeight s y i)

def arrivals (J : Mask n) (f : Fin (n+1) → ℝ) (j : JumpSlot J) :=
  (∑ i, f (forward j i).val) + ∑ i, f (prevSlot (reverseOrder j i).val)

theorem slot_gain (hr : 0 < R) (hn : 0 ≤ N) (ht : 1 ≤ T)
    (hs : T*(1/(100*R)) = 1000*N) (hu : 1/(100*R) ≤ N)
    (hl : L^2 = (n+1:ℝ)*T^2) (p : Grouping R N L s r)
    (y : Label n) (fit : Fits T p y) (j : JumpSlot J) :
    900*slotActive hr p j*N ≤ arrivals J (updatedLog N L s y) j - slotBase p j := by
  have a := (p j).1.side_gain hr hn ht hs hu hl
    ((card_le_univ _).trans_eq (Fintype.card_fin _)) _ (fit j).1
  have b := (p j).2.side_gain hr hn ht hs hu hl
    ((card_le_univ _).trans_eq (Fintype.card_fin _)) _ (fit j).2
  simp only [leftView,rightView,view,dif_pos (Fin.isLt _),Fin.eta,leftData,rightData] at a b
  simp only [slotActive,Nat.cast_add,arrivals,updatedLog,slotBase]
  linarith

#print axioms slot_gain
end
end LongRunVariance.Symbol.Propagation

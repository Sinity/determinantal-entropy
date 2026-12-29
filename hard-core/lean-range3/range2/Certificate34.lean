import Chunks
import Sound34

namespace Finite28
open Fast Lean.Grind
set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def scaledBound : Rat :=
  -393975196963317518028146594554659151457684846107799281911438721768761483172638387690985316344328303856613564040292308043604286376833018638794266831670557928084654033322231601619040937245222380411898142625598772467942398372140407202325754481248167612632755304972411556

theorem residual34 : upper (poly output) = scaledBound ∧ output.length = 220 := by
  decide +kernel

/-- Acceptance using the integer recurrence and the original rational cap. -/
theorem accepted34 : valid data34 = true ∧ data34.words.length = 212 ∧
    data34.squares.length = 8 ∧ groups.flatten = data34.words ∧
    bases.map (fun b => (poly b.1,b.2)) = data34.squares ∧
    upper (poly (result (collect id (groups.map rows)) (squares bases))) < 0 := by
  refine ⟨valid34.1,valid34.2.1,valid34.2.2.1,allWords,allSquares,?_⟩
  rw [computed]
  change upper (poly output) < 0
  rw [residual34.1]
  decide +kernel

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
theorem exclude34 (f : Embed R) (a : Nat → R) {C : List Bool → List Bool → R}
    (lo : ∀ j, 0 ≤ a j) (hi : ∀ j, a j ≤ f.q (p ^ ((j+1)/2)))
    (h : Cylinders f a 34 C) : False := by
  apply exclude f _ (runBox f a lo hi) _ accepted34.2.2.2.2.2
  apply resultNN f a h
  rw [allWords]
  intro b hb
  have hw := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid34.1).1).2
  have row := List.all_eq_true.mp hw b hb
  exact eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp row).1).2

#print axioms residual34
#print axioms accepted34
#print axioms exclude34
end Finite28

namespace Finite28
open Fast
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

/-- The strict margin for the reweighted 34-site certificate. -/
theorem margin34 :
    (data34.words.map Prod.snd).sum = 19424903263489036710504266113808159395534606162 ∧
    upper (poly output) /
      (10^32 * 843779^35 * ((data34.words.map Prod.snd).sum : Rat)) < -7 / 10^20 := by
  rw [residual34.1]
  decide +kernel
#print axioms margin34
end Finite28

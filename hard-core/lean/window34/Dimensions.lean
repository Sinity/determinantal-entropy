import Data34
namespace Finite28
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
theorem valid34 : valid data34 = true ∧ data34.words.length = 212 ∧
    data34.squares.length = 8 ∧ data34.n = 34 := by decide +kernel
#print axioms valid34
end Finite28

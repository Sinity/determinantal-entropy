import Certificate34

namespace Finite28.Fast
set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

-- Geometry checks alone cannot detect this one-unit weight error.
theorem wrongWordWeight :
    rows (g23.set 6 (w211.1,w211.2+1)) ≠ v23 := by decide +kernel

-- Keep all eight supports, erase the weight of the first square.
theorem wrongSquareWeight :
    0 ≤ upper (poly (result (collect id values)
      (squares (bases.set 0 (b0.1,0))))) := by decide +kernel

example : valid {data34 with words := [(w0.1,0)]} = false := by decide +kernel
example : valid {data34 with words := [(w0.1.tail,1)]} = false := by decide +kernel
example : admissible [true,true] = false := by decide +kernel
example : fits 34 [([8],1)] = true := by decide +kernel
example : fits 34 [([9],1)] = false := by decide +kernel
example : fits 34 [([1],1)] = false := by decide +kernel

#print axioms wrongWordWeight
#print axioms wrongSquareWeight
end Finite28.Fast

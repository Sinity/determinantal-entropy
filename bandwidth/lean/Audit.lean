-- Prints the statement, the declarations and their axioms. Run: lake env lean Audit.lean
import Bandwidth

#print Bandwidth.OneSite
#print Bandwidth.Upper
#print Bandwidth.LowerProjection
#print Bandwidth.Lower
#check (Bandwidth.worst : Bandwidth.OneSite)
#check (Bandwidth.upper : Bandwidth.Upper)
#check (Bandwidth.lowerProjection : Bandwidth.LowerProjection)
#check (Bandwidth.lowerBound : Bandwidth.Lower)
#check @Bandwidth.IsKernel.existsUnique
#check @Bandwidth.loss_nonneg
#print axioms Bandwidth.worst
#print axioms Bandwidth.upper
#print axioms Bandwidth.lowerProjection
#print axioms Bandwidth.lowerBound
#print axioms Bandwidth.IsKernel.existsUnique
#print axioms Bandwidth.loss_nonneg

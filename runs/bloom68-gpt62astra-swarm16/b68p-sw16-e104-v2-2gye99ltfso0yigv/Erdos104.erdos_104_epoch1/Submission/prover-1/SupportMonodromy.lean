import Submission.SupportPairTransport
namespace Erdos104.SupportMonodromy
noncomputable section
open Polynomial IntermediateField
open scoped IntermediateField
variable {k T L : Type*} [Field k] [Field T] [Field L] [Algebra k T]
  [Algebra k L] [Algebra T L] [IsScalarTower k T L]
section Pair
variable [Normal T L] (c : Center k T) (f : k[X][X]) [IsDomain (ProductRing f)] [CharZero k]
end Pair
abbrev rootAction (p : T[X]) (L : Type*) [Field L] [Algebra T L] : Gal(L/T) →* Equiv.Perm (p.rootSet L) :=
  MulAction.toPermHom _ _
end
end Erdos104.SupportMonodromy

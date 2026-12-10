import Submission.Erdos713.BoolGridData

/-! Interior degrees, and the simultaneous peeling estimates for a K-core. -/
namespace Erdos713.BoolNet
open scoped Classical
variable {X : Type*} [Fintype X] (Q : SimpleGraph X)
noncomputable def setDg (S : Finset X) (x : X) : ℕ := ((N Q x) ∩ S).card
noncomputable def setCoDg (S : Finset X) (x y : X) : ℕ := (((N Q x) ∩ (N Q y)) ∩ S).card
noncomputable def interior (S : Finset X) : ℕ := ∑ x ∈ S, setDg Q S x
structure CoreCert (K : ℕ) (W : Finset X) : Prop where
  keep : ∀ x ∈ W, K ≤ setDg Q W x
  degLoss : (∑ x : X, Dg Q x) ≤ interior Q W + 2*K * Fintype.card X
  cdLoss : (∑ x ∈ W, ∑ y ∈ W, (CoDg Q x y - setCoDg Q W x y)) ≤ K^2 * Fintype.card X
end Erdos713.BoolNet

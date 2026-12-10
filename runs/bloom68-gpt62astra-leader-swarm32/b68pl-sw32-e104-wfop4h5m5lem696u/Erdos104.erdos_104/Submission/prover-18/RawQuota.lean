import Submission.RawContacts

namespace Erdos104.ScalarContact
open TauCeti

/-- Actual regular contact records on the given site type obey one quantitative sparsity
bound, at the specified height and capacity. -/
def Quota {k F : Type*} [Field k] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    (I : Type*) [Fintype I] (q H K : ℕ) : Prop :=
  ∀ (N : ℕ) (t : Raw hF I (Fin N) H K), q*t.marks.card ≤ (Fintype.card I)^2*H

end Erdos104.ScalarContact

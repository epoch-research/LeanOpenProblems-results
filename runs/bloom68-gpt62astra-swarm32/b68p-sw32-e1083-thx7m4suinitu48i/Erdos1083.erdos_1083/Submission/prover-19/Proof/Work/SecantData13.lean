import Submission.Proof.Work.Velocities13

/-! # Field rank and generic-spanning condition for the secant-tuple argument -/

namespace Erdos1083.Secant13
open Module Submodule Erdos1083.Velocities13
noncomputable section
variable (K : Type*) [Field K] {F I : Type*} [Field F] [Algebra K F]


abbrev rk (x : I → F) : ℕ := finrank F (Vel K x)





def Defined (M : Submodule F (I → F)) : Prop :=
  ∃ S : Set (I → K), M = span F ((fun v i ↦ algebraMap K F (v i)) '' S)




structure DenseAt (Y : Set (I → F)) (j : ℕ) : Prop where
  rank_le : ∀ x ∈ Y, rk K x ≤ j
  full : ∀ (L : IntermediateField K F) (x : I → F), x ∈ Y → j ≤ rk L x →
    ∀ M : Submodule F (I → F), Defined L M → x ∈ M → Y ⊆ M

end
end Erdos1083.Secant13

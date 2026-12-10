import Submission.E126FiberDiagonal

/-! The active-fiber bridge from finite threshold data to the signed laminar
arithmetic certificate.  No existence assertion about arithmetic threshold data
is used: the threshold system is an explicit input. -/
namespace E126Architecture
open Finset Interfaces

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]

/-- A compatible extension of the shared certificate, carrying the uniform
Gram-diagonal estimate required by compression. -/
structure BoundedArithmeticCertificate (F : I → I → ℝ)
    extends ArithmeticCertificate (P := P) F where
  diag_bound : ∀ (R : ℝ), 0 ≤ R → (∀ i j, F i j ≤ R) →
    ∀ i, family.Z i i ≤ (Fintype.card P : ℝ) * R

namespace ThresholdData
variable {F : I → I → ℝ} (T : ThresholdData (P := P) F)

/-- Every supplied threshold system gives the shared arithmetic certificate. -/
noncomputable def arithmeticCertificate : ArithmeticCertificate (P := P) F where
  family := T.family
  F_symm := T.F_symm
  F_diag := T.F_diag
  pair_mass := T.family_pair_mass
  offdiag_nonpos := T.family_offdiag_nonpos

/-- The full bridge, including diagonal control, as reusable certificate data. -/
noncomputable def boundedCertificate : BoundedArithmeticCertificate (P := P) F where
  toArithmeticCertificate := T.arithmeticCertificate
  diag_bound := T.family_diag_bound

@[simp] lemma arithmeticCertificate_family : T.arithmeticCertificate.family = T.family := rfl

@[simp] lemma boundedCertificate_family : T.boundedCertificate.family = T.family := rfl

end ThresholdData

/-- Public existence form of the bridge; the family is the active occurrence
family constructed from `T`, and the shared interface is unchanged. -/
theorem threshold_certificate {F : I → I → ℝ} (T : ThresholdData (P := P) F) :
    ∃ C : ArithmeticCertificate (P := P) F,
      ∀ (R : ℝ), 0 ≤ R → (∀ i j, F i j ≤ R) →
        ∀ i, C.family.Z i i ≤ (Fintype.card P : ℝ) * R :=
  ⟨T.arithmeticCertificate, T.family_diag_bound⟩

end E126Architecture

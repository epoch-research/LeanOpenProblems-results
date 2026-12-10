import Submission.FamilyRank
import Submission.ReindexFamily
import Submission.KummerCylinder

/-! # The family estimate for a weighted visible kernel

Finite presentations for the bounded part of the evaluation kernel have
isolated components of several dimensions. Keeping the components of one
dimension at a time gives the exact comparison constant `card V + 1`.
-/

namespace Erdos1083.ProjectedCharge

open MvPolynomial WeightedDescent

variable {K V H B : Type*} [Field K] [CharZero K]

/-- The isolated-family estimate for every finite bounded presentation. -/
theorem familyLower_fin {d D : ℕ} (S : Finset (MvPolynomial (Fin d) K))
    (hS : ∀ f ∈ S, f.totalDegree ≤ D) :
    IsolatedFamilyLower (Ideal.span (S : Set (MvPolynomial (Fin d) K))) D := by
  classical
  intro U r n hU
  have he : Set.range (fun i : S => i.val) = (S : Set (MvPolynomial (Fin d) K)) :=
    Subtype.range_coe
  simp only [← he] at hU
  simpa only [Fintype.card_fin] using
    FamilyInterpolation.hilb_family_lower_fin (fun i : S => i.val) (fun i => hS i i.property) U hU n

variable [Fintype V] [CommRing B] [Algebra K B]

/-- The finite-family Hilbert lower bound for a bounded evaluation kernel,
including kernels with mixed-dimensional schemes. -/
theorem baseFamilyLower (φ : MvPolynomial V K →ₐ[K] B) (D : ℕ) :
    IsolatedFamilyLower (BaseSupport.baseIdeal φ D) D :=
  familyLower_of_fin_presentation φ D (fun S hS => familyLower_fin S hS)

/-- The root comparison hypothesis of the rank/occupancy theorem on any
canonical cylinder, with no uninstantiated algebraic estimate. -/
theorem rootFiberEstimate [Fintype H] (D : ℕ) (hD : 0 < D)
    (φ : MvPolynomial V K →ₐ[K] B) :
    FiberEstimate _ _
      (kummerCylinderD D hD (ordinaryDegreeWitness K V) (ordinaryDegreeWitness K (V ⊕ H)))
      (BaseSupport.baseIdeal φ D) (Fintype.card V + 1) D :=
  fiberEstimate_of_familyLower _ _ _ rfl rfl _ _ (baseFamilyLower φ D)

end Erdos1083.ProjectedCharge

import Submission.ShiftedException
import Submission.ExceptionalEuclidean

/-! # Specializing a shifted exceptional chart

`exception_of_shifted_chart` supplies one Witt plane over `k`, with source on `inr`
and target on `inl` of the physical generic point. Its stored evaluation ideal is
exactly the original chart prime, so the *same* plane contains every owned pair.
-/

noncomputable section
namespace Erdos1083.ShiftedExceptionOwnership

open MvPolynomial MixedFrameField ShiftedException NormField ExceptionalEuclidean

variable {k E : Type} [Field k] [Field E] [Algebra k E] {d : ℕ}
variable (k) (P : Ideal (Pol d E)) [P.IsPrime] (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E)

/-- Intrinsic source tuple, in the point field rather than the frame field. -/
abbrev genSource := pointCoord k (physGen P U c) ∘ Sum.inr

/-- Intrinsic target tuple, in the same point field. -/
abbrev genTarget := pointCoord k (physGen P U c) ∘ Sum.inl

/-- Use this equality to rewrite the left side of the ownership hypotheses of
`ExceptionalEuclidean.physical_of_shifted` and `ExceptionalEuclidean.angular_of_shifted`. -/
theorem hP_genericIDE :
    genericIDE (L := funcField E P) U c (genSource k P U c) (genTarget k P U c) = P := by
  change RingHom.ker (aeval (R := E) (stored U c (physGen P U c))).toRingHom = P
  rw [stored_physGen, ker_frac]

section Sample
variable {W L : Type*} [Field W] [Field L] [Algebra k W] [Algebra k L]
  [Algebra E L] [IsScalarTower k E L] [Algebra W L] [IsScalarTower k W L]

/-- From ownership in the stored chart to vanishing of all intrinsic equations.
Only the actual coordinates need to embed in `L`; the chart's function field need not. -/
theorem pointIdeal_le (x' y' : Fin d → W)
    (hq : P ≤ RingHom.ker (aeval (R := E)
      (ChartOwnership.frame U c (algebraMap W L ∘ x') (algebraMap W L ∘ y'))).toRingHom) :
    RingHom.ker (aeval (R := k) (Sum.elim (genSource k P U c) (genTarget k P U c))).toRingHom ≤
      RingHom.ker (aeval (R := k) (Sum.elim x' y')).toRingHom :=
  ChartOwnership.unframe_ownership (L := funcField E P) (L' := L) U c _ _ x' y'
    ((hP_genericIDE k P U c).le.trans hq)

/-- Preserve the given witness `H` from the classification, including when the
specialization is singular. -/
theorem rel_of_le (H : WittPivot.Plane k (Fin d)) (hH : H.Rel (genSource k P U c) (genTarget k P U c))
    (x' y' : Fin d → W) (hq : P ≤ RingHom.ker (aeval (R := E)
      (ChartOwnership.frame U c (algebraMap W L ∘ x') (algebraMap W L ∘ y'))).toRingHom) :
    H.Rel x' y' :=
  H.specialize hH (pointIdeal_le k P U c x' y' hq)

end Sample

/-- Choose the plane *before* specializing. A single witness works for every actual
pair whose shifted evaluation kernel contains `P`, even over different sample fields. -/
theorem unowned_to_Rel
    (h : ∃ H : WittPivot.Plane k (Fin d), H.Rel (genSource k P U c) (genTarget k P U c)) :
    ∃ H : WittPivot.Plane k (Fin d), H.Rel (genSource k P U c) (genTarget k P U c) ∧
      ∀ {W L : Type*} [Field W] [Field L] [Algebra k W] [Algebra k L] [Algebra E L]
        [IsScalarTower k E L] [Algebra W L] [IsScalarTower k W L] (x' y' : Fin d → W),
        P ≤ RingHom.ker (aeval (R := E)
          (ChartOwnership.frame U c (algebraMap W L ∘ x') (algebraMap W L ∘ y'))).toRingHom → H.Rel x' y' := by
  obtain ⟨H, hH⟩ := h
  refine ⟨H, hH, ?_⟩
  intro W L _ _ _ _ _ _ _ _ x' y' hq
  exact rel_of_le k P U c H hH x' y' hq

end Erdos1083.ShiftedExceptionOwnership

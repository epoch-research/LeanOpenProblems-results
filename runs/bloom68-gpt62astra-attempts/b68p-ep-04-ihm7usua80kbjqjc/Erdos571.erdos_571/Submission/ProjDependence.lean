import Submission.PolySpec

/-! # A relation valid under specialization on a principal open set

Work in the polynomial ring in the inputs localized at the common denominator. Its
transcendence degree is still the number of inputs. The universal property of this
localization transfers a relation to *every* specialization with nonzero denominator.
-/

namespace E571.Poly.ProjectionProof

open MvPolynomial Fintype Algebra

/-- With fewer inputs than outputs, a tuple of fractions `N i / D` has a nonzero
polynomial relation over the ground field, valid wherever the fractions are defined. -/
theorem rational_relation {K I O : Type} [Field K] [Fintype I] [Fintype O]
    (hc : card I < card O) (D : MvPolynomial I K) (N : O → MvPolynomial I K) :
    ∃ P : MvPolynomial O K, P ≠ 0 ∧
      ∀ {L : Type} [Field L] [Algebra K L] (f : MvPolynomial I K →ₐ[K] L) (o : O → L),
        f D ≠ 0 → (∀ i, f (N i) = f D * o i) → aeval o P = 0 := by
  classical
  by_cases hD : D = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    intro L _ _ f o hf _
    exact (hf (by simp [hD])).elim
  let R := MvPolynomial I K
  let T := Localization.Away D
  let : IsDomain T := Localization.Away.isDomain hD
  let : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective R T).mpr
    (IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors hD))
  let : Algebra.IsAlgebraic R T := IsLocalization.isAlgebraic T (Submonoid.powers D)
  let u (i : O) : T := algebraMap R T (N i) * IsLocalization.Away.invSelf D
  have hdep : ¬ AlgebraicIndependent K u := by
    intro hi
    have hle := hi.cardinalMk_le_trdeg
    rw [← trdeg_add_eq K R, trdeg_eq_zero (R := R) (A := T), add_zero] at hle
    exact hc.not_ge (by simpa [R, Cardinal.mk_fintype] using hle)
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨P, hP, hn⟩ := hdep
  refine ⟨P, hn, ?_⟩
  intro L _ _ f o hf ho
  let φ : T →ₐ[K] L := IsLocalization.Away.liftAlgHom D (isUnit_iff_ne_zero.mpr hf)
  have hφ (r : R) : φ (algebraMap R T r) = f r :=
    IsLocalization.Away.lift_eq D (isUnit_iff_ne_zero.mpr hf) r
  have hu (i : O) : algebraMap R T D * u i = algebraMap R T (N i) := by
    simp [u, mul_left_comm (algebraMap R T D)]
  have he : (fun i => φ (u i)) = o := by
    funext i
    apply mul_left_cancel₀ hf
    calc f D * φ (u i) = φ (algebraMap R T D * u i) := by rw [map_mul φ (algebraMap R T D) (u i), hφ]
         _ = f (N i) := by rw [hu, hφ]
         _ = f D * o i := ho i
  rw [← he, ← comp_aeval_apply, hP, map_zero]

end E571.Poly.ProjectionProof

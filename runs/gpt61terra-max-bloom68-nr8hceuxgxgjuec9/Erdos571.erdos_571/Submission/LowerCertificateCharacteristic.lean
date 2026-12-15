import Submission.LowerCertificateAlgebra
import Mathlib.NumberTheory.Divisors

/-!
# Good characteristics and flattening an integral certificate

A single nonzero integer coefficient suffices to bound the exceptional
characteristics of any nonzero integral polynomial.  The certificate may
also be flattened into an ordinary integer polynomial ring in the disjoint
union of the coefficient and witness variables.
-/

open MvPolynomial Finset
open scoped BigOperators

namespace E571LowerCertificate

/-- For a nonzero integral polynomial, any characteristic in which its
reduction is the zero polynomial divides one fixed nonzero natural number. -/
theorem integer_polynomial_bad_characteristics {C : Type*} (Δ : MvPolynomial C ℤ)
    (hΔ : Δ ≠ 0) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (K : Type*) [CommRing K] (p : ℕ) [CharP K p],
      MvPolynomial.map (algebraMap ℤ K) Δ = 0 → p ∣ N := by
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hΔ
  refine ⟨(MvPolynomial.coeff m Δ).natAbs, Int.natAbs_ne_zero.mpr hm, ?_⟩
  intro K _ p _ hzero
  have hz := congrArg (MvPolynomial.coeff m) hzero
  have hz' : ((MvPolynomial.coeff m Δ : ℤ) : K) = 0 := by
    simpa only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, eq_intCast] using hz
  exact Int.natCast_dvd.mp ((CharP.intCast_eq_zero_iff K p _).mp hz')

/-- The finite explicit exceptional set may be taken to be the divisors of
one nonzero integer coefficient. It excludes no characteristic-zero field. -/
theorem integer_polynomial_good_outside_finite_set {C : Type*}
    (Δ : MvPolynomial C ℤ) (hΔ : Δ ≠ 0) :
    ∃ bad : Finset ℕ, 0 ∉ bad ∧ ∀ (K : Type*) [Field K],
      ringChar K ∉ bad → MvPolynomial.map (algebraMap ℤ K) Δ ≠ 0 := by
  obtain ⟨N, hN, hbad⟩ := integer_polynomial_bad_characteristics Δ hΔ
  refine ⟨N.divisors, ?_, ?_⟩
  · simp [Nat.mem_divisors, hN]
  · intro K _ hout hzero
    apply hout
    exact Nat.mem_divisors.mpr ⟨hbad K (ringChar K) hzero, hN⟩

/-- Flatten a constant polynomial in `R[C][V]` to the coefficient block in
`R[V ⊕ C]`. -/
theorem flatten_C {R C V : Type*} [CommRing R] (p : MvPolynomial C R) :
    (MvPolynomial.sumAlgEquiv R V C).symm (MvPolynomial.C p) =
      MvPolynomial.rename Sum.inr p := by
  apply (MvPolynomial.sumAlgEquiv R V C).injective
  simp only [AlgEquiv.apply_symm_apply]
  have h := DFunLike.congr_fun (MvPolynomial.sumAlgEquiv_comp_rename_inr R V C) p
  simpa [MvPolynomial.algebraMap_eq] using h.symm

/-- The finite-sum certificate in the ordinary integer polynomial ring in
all witness variables and all coefficient variables. -/
theorem generic_no_solution_flat_certificate
    {R C V E : Type*} [CommRing R] [IsDomain R] [Finite V] [Fintype E]
    (eqs : E → MvPolynomial V (MvPolynomial C R))
    (hno : ∀ x : V → CoefficientClosure R C,
      ∃ e, MvPolynomial.aeval x
        (MvPolynomial.map (algebraMap (MvPolynomial C R) (CoefficientFraction R C))
          (eqs e)) ≠ 0) :
    ∃ (Δ : MvPolynomial C R) (H : E → MvPolynomial (V ⊕ C) R),
      Δ ≠ 0 ∧ MvPolynomial.rename Sum.inr Δ =
        ∑ e, H e * (MvPolynomial.sumAlgEquiv R V C).symm (eqs e) := by
  classical
  obtain ⟨Δ, H, hΔ, hH⟩ := generic_no_solution_certificate_sum eqs hno
  refine ⟨Δ, fun e => (MvPolynomial.sumAlgEquiv R V C).symm (H e), hΔ, ?_⟩
  have h := congrArg (MvPolynomial.sumAlgEquiv R V C).symm hH
  simpa only [flatten_C, map_sum, map_mul] using h

#print axioms integer_polynomial_bad_characteristics
#print axioms integer_polynomial_good_outside_finite_set
#print axioms flatten_C
#print axioms generic_no_solution_flat_certificate

end E571LowerCertificate

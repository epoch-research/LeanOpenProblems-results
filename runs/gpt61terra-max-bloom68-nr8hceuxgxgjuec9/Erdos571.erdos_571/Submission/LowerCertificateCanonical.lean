import Submission.LowerCertificateMain

/-!
# Using the original canonical generic bound

The integral coefficient fraction field embeds into the rational-coefficient
fraction field, and this embedding extends to their algebraic closures.
Consequently any witness size excluded by the original canonical theorem can
be used unchanged in the integral certificate.
-/

open Set Finset MvPolynomial
open scoped BigOperators
open E571LowerTrdeg

namespace E571LowerCertificate

set_option maxHeartbeats 500000

/-- Send an integer coefficient polynomial into the rational-function field
on the same indeterminates. -/
noncomputable def integerPolyToRatFraction (C : Type*) :
    MvPolynomial C ℤ →+* FractionRing (MvPolynomial C ℚ) :=
  (algebraMap (MvPolynomial C ℚ) (FractionRing (MvPolynomial C ℚ))).comp
    (MvPolynomial.map (algebraMap ℤ ℚ))

theorem integerPolyToRatFraction_injective (C : Type*) :
    Function.Injective (integerPolyToRatFraction C) := by
  exact (IsFractionRing.injective _ _).comp
    (MvPolynomial.map_injective _ (IsFractionRing.injective ℤ ℚ))

/-- The induced embedding of the two fraction fields. -/
noncomputable def integerFractionToRatFraction (C : Type*) :
    CoefficientFraction ℤ C →+* FractionRing (MvPolynomial C ℚ) :=
  IsFractionRing.lift (K := CoefficientFraction ℤ C)
    (g := integerPolyToRatFraction C) (integerPolyToRatFraction_injective C)

/-- The induced embedding into the rational generic algebraic closure. -/
noncomputable def integerFractionToRatClosure (C : Type*) :
    CoefficientFraction ℤ C →+* GenericClosure ℚ C :=
  (algebraMap (FractionRing (MvPolynomial C ℚ)) (GenericClosure ℚ C)).comp
    (integerFractionToRatFraction C)

/-- Extend the coefficient-field map to an embedding of algebraic closures. -/
noncomputable def integerToRationalGenericClosure (C : Type*) :
    CoefficientClosure ℤ C →+* GenericClosure ℚ C := by
  letI : Algebra (CoefficientFraction ℤ C) (GenericClosure ℚ C) :=
    (integerFractionToRatClosure C).toAlgebra
  exact (IsAlgClosed.lift (R := CoefficientFraction ℤ C)
    (S := CoefficientClosure ℤ C) (M := GenericClosure ℚ C)).toRingHom

/-- The embedding sends each integral generic indeterminate to the identical
indeterminate in the canonical rational generic closure. -/
theorem integerToRationalGenericClosure_variables (C : Type*) (i : C) :
    integerToRationalGenericClosure C (integerClosureVariables C i) =
      closureVariables ℚ C i := by
  letI : Algebra (CoefficientFraction ℤ C) (GenericClosure ℚ C) :=
    (integerFractionToRatClosure C).toAlgebra
  change (IsAlgClosed.lift (R := CoefficientFraction ℤ C)
    (S := CoefficientClosure ℤ C) (M := GenericClosure ℚ C))
      (algebraMap (CoefficientFraction ℤ C) (CoefficientClosure ℤ C)
        (integerGenericVariables C i)) = _
  rw [AlgHom.commutes]
  change integerFractionToRatClosure C (integerGenericVariables C i) = _
  simp [integerFractionToRatClosure, integerFractionToRatFraction,
    integerGenericVariables, integerPolyToRatFraction, closureVariables, genericVariables,
    IsFractionRing.lift_algebraMap]

/-- An integral polynomial system commutes with every field homomorphism,
including the coefficient and witness assignments simultaneously. -/
theorem systemEval_map_fieldHom {K L C V : Type*} [Field K] [Field L]
    (φ : K →+* L) (c : C → K) (x : V → K)
    (p : MvPolynomial V (MvPolynomial C ℤ)) :
    φ (systemEval c x p) = systemEval (φ ∘ c) (φ ∘ x) p := by
  have hcoeff : φ.comp (MvPolynomial.aeval (R := ℤ) c).toRingHom =
      (MvPolynomial.aeval (R := ℤ) (φ ∘ c)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n
      simp
    · intro i
      simp
  have hsystem : φ.comp (systemEval (R := ℤ) c x) =
      systemEval (R := ℤ) (φ ∘ c) (φ ∘ x) := by
    apply MvPolynomial.ringHom_ext
    · intro q
      change φ (systemEval c x (MvPolynomial.C q)) =
        systemEval (φ ∘ c) (φ ∘ x) (MvPolynomial.C q)
      simp only [systemEval_C]
      exact RingHom.congr_fun hcoeff q
    · intro v
      change φ (systemEval c x (MvPolynomial.X v)) =
        systemEval (φ ∘ c) (φ ∘ x) (MvPolynomial.X v)
      simp
  exact RingHom.congr_fun hsystem p

/-- Exclusion of a family descends along a coefficient-preserving field
homomorphism.  The proof maps the explicit polynomial witnesses and then
reconstructs the tagged copies; it does not assume disjoint copies. -/
theorem rooted_family_forbidden_of_fieldHom
    {W K L : Type*} [Fintype W] [DecidableEq W] [Field K] [Field L]
    (G : SimpleGraph W) (U : Finset W) (b d P : ℕ) (φ : K →+* L)
    (c : CoeffIndex U b d → K)
    (hno : ∀ (root : W → Tagged b L) (f : Fin P → (W ↪ Tagged b L)),
      Function.Injective f →
        (∀ i, f i ∈ rootedCopySet G U b d (φ ∘ c) root) → False) :
    ∀ (root : W → Tagged b K) (f : Fin P → (W ↪ Tagged b K)),
      Function.Injective f → (∀ i, f i ∈ rootedCopySet G U b d c root) → False := by
  intro root f hinj hf
  obtain ⟨colors, hcolors, x, hx⟩ := rooted_family_has_witness G U b d P c root f hinj hf
  have hx' : ∀ e, systemEval (φ ∘ c) (φ ∘ x) (witnessEqs G U b d P colors e) = 0 := by
    intro e
    rw [← systemEval_map_fieldHom]
    rw [hx e, map_zero]
  obtain ⟨root', f', hinj', hf'⟩ := witness_solution_gives_family G U b d P colors hcolors
    (φ ∘ c) (φ ∘ x) hx'
  exact hno root' f' hinj' (fun i => (hf' i).1)

/-- Any witness size excluded in the existing canonical rational generic
closure gives a single common integral certificate, with the *same* size. -/
theorem canonical_bound_common_certificate
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (b d P : ℕ)
    (hno : ∀ (root : W → Tagged b (GenericClosure ℚ (CoeffIndex U b d)))
      (f : Fin P → (W ↪ Tagged b (GenericClosure ℚ (CoeffIndex U b d)))),
      Function.Injective f →
        (∀ i, f i ∈ rootedCopySet G U b d (closureVariables ℚ _) root) → False) :
    ∃ Δ : MvPolynomial (CoeffIndex U b d) ℤ, Δ ≠ 0 ∧
      ∀ colors : FamilyColor W P, FamilyColor.Admissible G U colors →
        MvPolynomial.C Δ ∈ Ideal.span (Set.range (witnessEqs G U b d P colors)) := by
  let φ := integerToRationalGenericClosure (CoeffIndex U b d)
  have hcoeff : φ ∘ integerClosureVariables (CoeffIndex U b d) =
      closureVariables ℚ (CoeffIndex U b d) := by
    funext i
    exact integerToRationalGenericClosure_variables _ i
  have hno' : ∀ (root : W → Tagged b (GenericClosure ℚ (CoeffIndex U b d)))
      (f : Fin P → (W ↪ Tagged b (GenericClosure ℚ (CoeffIndex U b d)))),
      Function.Injective f →
        (∀ i, f i ∈ rootedCopySet G U b d (φ ∘ integerClosureVariables _) root) → False := by
    rw [hcoeff]
    exact hno
  have hnoInt := rooted_family_forbidden_of_fieldHom G U b d P φ
    (integerClosureVariables _) hno'
  exact common_witness_certificate_of_generic G U b d P hnoInt

open Classical in
/-- The exact canonical witness size transfers with one nonzero integral
polynomial, a single finite exceptional set, and a literal ideal identity
for every admissible family coloring. -/
theorem canonical_bound_integral_obstruction
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (b d P : ℕ)
    (hno : ∀ (root : W → Tagged b (GenericClosure ℚ (CoeffIndex U b d)))
      (f : Fin P → (W ↪ Tagged b (GenericClosure ℚ (CoeffIndex U b d)))),
      Function.Injective f →
        (∀ i, f i ∈ rootedCopySet G U b d (closureVariables ℚ _) root) → False) :
    ∃ (Δ : MvPolynomial (CoeffIndex U b d) ℤ) (bad : Finset ℕ),
      Δ ≠ 0 ∧ 0 ∉ bad ∧
      (∀ (K : Type*) [Field K], ringChar K ∉ bad →
        MvPolynomial.map (algebraMap ℤ K) Δ ≠ 0) ∧
      (∀ colors : FamilyColor W P, FamilyColor.Admissible G U colors →
        ∃ H : WitnessEq G U b P colors →
          MvPolynomial (WitnessVar W b P colors ⊕ CoeffIndex U b d) ℤ,
          MvPolynomial.rename Sum.inr Δ = ∑ e, H e *
            (MvPolynomial.sumAlgEquiv ℤ (WitnessVar W b P colors) (CoeffIndex U b d)).symm
              (witnessEqs G U b d P colors e)) ∧
      ∀ (K : Type*) [Field K] (c : CoeffIndex U b d → K),
        MvPolynomial.aeval c Δ ≠ 0 →
        ∀ (L : Type*) [Field L] [Algebra K L]
          (root : W → Tagged b L) (f : Fin P → (W ↪ Tagged b L)),
          Function.Injective f →
            (∀ i, f i ∈ rootedCopySet G U b d ((algebraMap K L) ∘ c) root) → False := by
  obtain ⟨Δ, hΔ, hcert⟩ := canonical_bound_common_certificate G U b d P hno
  obtain ⟨bad, hzero, hgood⟩ := integer_polynomial_good_outside_finite_set Δ hΔ
  refine ⟨Δ, bad, hΔ, hzero, hgood, ?_, ?_⟩
  · intro colors hc
    exact common_certificate_flat_identity G U b d P Δ hcert colors hc
  · intro K _ c hc L _ _ root f hinj hf
    have hcL := integer_aeval_ne_zero_of_extension (L := L) Δ c hc
    exact common_certificate_forbids_rooted_family G U b d P Δ hcert
      ((algebraMap K L) ∘ c) hcL root f hinj hf

open Classical in
/-- At the degree of Section 4.2, the same `P` witnessing
`canonical_generic_host_no_large_rooted_family` also works simultaneously
after every nonvanishing integral specialization and every field extension. -/
theorem canonical_fixed_degree_integral_obstruction
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b : ℕ) (hb : G.edgeFinset.card = b) :
    let D := ((b * (rootIndices U).card + 1) * b - 1)
    ∃ P : ℕ,
      (∀ (root : W → Tagged b (GenericClosure ℚ (CoeffIndex U b D)))
        (f : Fin P → (W ↪ Tagged b (GenericClosure ℚ (CoeffIndex U b D)))),
        Function.Injective f →
          (∀ i, f i ∈ rootedCopySet G U b D (closureVariables ℚ _) root) → False) ∧
      ∃ (Δ : MvPolynomial (CoeffIndex U b D) ℤ) (bad : Finset ℕ),
        Δ ≠ 0 ∧ 0 ∉ bad ∧
        (∀ (K : Type*) [Field K], ringChar K ∉ bad →
          MvPolynomial.map (algebraMap ℤ K) Δ ≠ 0) ∧
        (∀ colors : FamilyColor W P, FamilyColor.Admissible G U colors →
          ∃ H : WitnessEq G U b P colors →
            MvPolynomial (WitnessVar W b P colors ⊕ CoeffIndex U b D) ℤ,
            MvPolynomial.rename Sum.inr Δ = ∑ e, H e *
              (MvPolynomial.sumAlgEquiv ℤ (WitnessVar W b P colors) (CoeffIndex U b D)).symm
                (witnessEqs G U b D P colors e)) ∧
        ∀ (K : Type*) [Field K] (c : CoeffIndex U b D → K),
          MvPolynomial.aeval c Δ ≠ 0 →
          ∀ (L : Type*) [Field L] [Algebra K L]
            (root : W → Tagged b L) (f : Fin P → (W ↪ Tagged b L)),
            Function.Injective f →
              (∀ i, f i ∈ rootedCopySet G U b D ((algebraMap K L) ∘ c) root) → False := by
  obtain ⟨P, hP⟩ := canonical_generic_host_no_large_rooted_family ℚ W G U hbalanced b hb
  refine ⟨P, hP, ?_⟩
  exact canonical_bound_integral_obstruction G U b _ P hP

#print axioms integerToRationalGenericClosure_variables
#print axioms systemEval_map_fieldHom
#print axioms rooted_family_forbidden_of_fieldHom
#print axioms canonical_bound_common_certificate
#print axioms canonical_bound_integral_obstruction
#print axioms canonical_fixed_degree_integral_obstruction

end E571LowerCertificate

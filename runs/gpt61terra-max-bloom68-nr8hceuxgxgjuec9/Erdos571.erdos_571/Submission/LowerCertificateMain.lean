import Submission.LowerCertificateTransfer

/-!
# One integer polynomial excludes every large rooted family

The witness size is the non-effective compactness bound, not the unproved
explicit Bézout bound.  The polynomial and all witness equations are over
`ℤ`; the theorem applies in arbitrary characteristic and even after passing
to arbitrary field extensions.  A finite set contains every characteristic
in which the polynomial's reduction could become the zero polynomial.
-/

open Set Finset MvPolynomial
open scoped BigOperators
open E571LowerTrdeg

namespace E571LowerCertificate

/-- A nonzero value of an integer polynomial stays nonzero after extending
the field. -/
theorem integer_aeval_ne_zero_of_extension
    {K L C : Type*} [Field K] [Field L] [Algebra K L]
    (Δ : MvPolynomial C ℤ) (c : C → K) (hc : MvPolynomial.aeval c Δ ≠ 0) :
    MvPolynomial.aeval ((algebraMap K L) ∘ c) Δ ≠ 0 := by
  have heq : MvPolynomial.aeval ((algebraMap K L) ∘ c) Δ =
      algebraMap K L (MvPolynomial.aeval c Δ) := by
    simpa only [Function.comp_def, IsScalarTower.toAlgHom_apply] using
      (MvPolynomial.comp_aeval_apply c (IsScalarTower.toAlgHom ℤ K L) Δ).symm
  rw [heq]
  exact (map_ne_zero (algebraMap K L)).mpr hc

open Classical in
/-- Every common ideal certificate admits, for each admissible coloring,
an explicit finite polynomial identity in `ℤ[coefficients,witnesses]`. -/
theorem common_certificate_flat_identity
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (b d P : ℕ)
    (Δ : MvPolynomial (CoeffIndex U b d) ℤ)
    (hcert : ∀ colors : FamilyColor W P, FamilyColor.Admissible G U colors →
      MvPolynomial.C Δ ∈ Ideal.span (Set.range (witnessEqs G U b d P colors)))
    (colors : FamilyColor W P) (hc : FamilyColor.Admissible G U colors) :
    ∃ H : WitnessEq G U b P colors →
        MvPolynomial (WitnessVar W b P colors ⊕ CoeffIndex U b d) ℤ,
      MvPolynomial.rename Sum.inr Δ = ∑ e, H e *
        (MvPolynomial.sumAlgEquiv ℤ (WitnessVar W b P colors) (CoeffIndex U b d)).symm
          (witnessEqs G U b d P colors e) := by
  obtain ⟨H, hH⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hcert colors hc)
  refine ⟨fun e => (MvPolynomial.sumAlgEquiv ℤ _ _).symm (H e), ?_⟩
  have h := congrArg (MvPolynomial.sumAlgEquiv ℤ (WitnessVar W b P colors)
    (CoeffIndex U b d)).symm hH.symm
  simpa only [flatten_C, map_sum, map_mul] using h

open Classical in
/-- At any interpolation degree, a single integral polynomial simultaneously
certifies all admissible colorings and excludes every large rooted family in
all fields and all field extensions.  All but finitely many characteristics
retain a nonzero reduction of this polynomial. -/
theorem generic_host_integral_obstruction
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b d : ℕ) (hb : G.edgeFinset.card = b)
    (hdegree : (b * (rootIndices U).card + 1) * b ≤ d + 1) :
    ∃ (P : ℕ) (Δ : MvPolynomial (CoeffIndex U b d) ℤ) (bad : Finset ℕ),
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
  obtain ⟨P, Δ, hΔ, hcert, hforbid⟩ :=
    generic_host_integer_certificate G U hbalanced b d hb hdegree
  obtain ⟨bad, hzero, hgood⟩ := integer_polynomial_good_outside_finite_set Δ hΔ
  refine ⟨P, Δ, bad, hΔ, hzero, hgood, ?_, ?_⟩
  · intro colors hc
    exact common_certificate_flat_identity G U b d P Δ hcert colors hc
  · intro K _ c hc L _ _ root f hinj hf
    have hcL := integer_aeval_ne_zero_of_extension (L := L) Δ c hc
    exact hforbid L ((algebraMap K L) ∘ c) hcL root f hinj hf

open Classical in
/-- Section 4.2–5 obstruction at the exact degree
`D = ((b * number_of_roots + 1) * b - 1)`. -/
theorem fixed_degree_integral_obstruction
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b : ℕ) (hb : G.edgeFinset.card = b) :
    let D := ((b * (rootIndices U).card + 1) * b - 1)
    ∃ (P : ℕ) (Δ : MvPolynomial (CoeffIndex U b D) ℤ) (bad : Finset ℕ),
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
  apply generic_host_integral_obstruction G U hbalanced b _ hb
  omega

#print axioms integer_aeval_ne_zero_of_extension
#print axioms common_certificate_flat_identity
#print axioms generic_host_integral_obstruction
#print axioms fixed_degree_integral_obstruction

end E571LowerCertificate

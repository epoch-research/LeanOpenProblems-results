import Submission.Graph.GenericFibersIncidence

/-!
# Generic exclusion gives a universal polynomial certificate

The bad-coefficient datum is defined over the original coefficient field, before
choosing any value field.  Algebraic closedness is needed only to rule out the
generic point.  For arbitrary extension fields, an actual copy already gives a
spectral image point; hence the final certificate quantifies over every field,
not merely algebraically closed fields.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Erdos571Proof.GenericFibers

open PolynomialSampling Constructible
attribute [local instance] Classical.propDecidable

section BadCoefficients

variable {V k : Type*} [Fintype V] [Field k] (H : SimpleGraph V) (a b d : ℕ)

/-- One fixed constructible image in coefficient space. -/
def badCoefficients : PrimeSpectrum.ConstructibleSetData
    (MvPolynomial (CoefficientIndex a (2 * b) d) k) :=
  projection Sum.inl (fullIncidence (k := k) H a b d)

/-- Chevalley's pointwise description, using the same data over every
algebraically closed extension. -/
theorem mem_badCoefficients_iff {K : Type*} [Field K] [Algebra k K] [IsAlgClosed K]
    (c : Coefficients K a (2 * b) d) :
    c ∈ points (badCoefficients (k := k) H a b d) ↔
      Nonempty (H.Copy (PolynomialGraph.graph c)) := by
  rw [badCoefficients, mem_projection_iff]
  constructor
  · rintro ⟨y, hy, hcy⟩
    obtain ⟨χ, hp⟩ := (mem_fullIncidence_iff H a b d y).mp hy
    change IsPlacement H χ (y ∘ Sum.inl) (fun v i => y (.inr (v, i))) at hp
    rw [hcy] at hp
    exact ⟨placementCopy H χ hp⟩
  · rintro ⟨f⟩
    exact ⟨Sum.elim c (fun p => PolynomialGraph.coordinates (f p.1) p.2),
      incidence_of_copy H a b d c f, rfl⟩

/-- This direction requires no algebraic closedness: an actual copy always
supplies a prime in the spectral image. -/
theorem point_mem_badCoefficients_of_copy {K : Type*} [Field K] [Algebra k K]
    (c : Coefficients K a (2 * b) d) (f : H.Copy (PolynomialGraph.graph c)) :
    point (k := k) c ∈ (badCoefficients (k := k) H a b d).toSet := by
  rw [badCoefficients, projection, imageData_toSet]
  refine ⟨point (Sum.elim c (fun p : V × Fin b => PolynomialGraph.coordinates (f p.1) p.2)),
    incidence_of_copy H a b d c f, ?_⟩
  rw [comap_point]
  congr 1
  funext j
  simp [mapPoint]

end BadCoefficients

/-- An algebraically independent tuple evaluates at the generic prime. -/
theorem point_eq_generic {k K ι : Type*} [Field k] [Field K] [Algebra k K]
    (c : ι → K) (hc : AlgebraicIndependent k c) :
    point (k := k) c = (⟨⊥, inferInstance⟩ : PrimeSpectrum (MvPolynomial ι k)) := by
  ext p
  change MvPolynomial.aeval c p = 0 ↔ p = 0
  exact map_eq_zero_iff (MvPolynomial.aeval c)
    (algebraicIndependent_iff_injective_aeval.mp hc)

/-- A generic graph that avoids `H` yields the actual nonzero hypersurface
certificate, universally over all Type-0 field extensions of `ZMod 2`. -/
theorem certificate_of_generic_free {V K : Type*} [Fintype V] [Field K]
    [Algebra (ZMod 2) K] [IsAlgClosed K]
    (H : SimpleGraph V) {a b d : ℕ} (hd : 1 ≤ d)
    (c : Coefficients K a (2 * b) d) (hc : AlgebraicIndependent (ZMod 2) c)
    (hfree : H.Free (PolynomialGraph.graph c)) : HasPolynomialCertificate H a b := by
  have hgeneric : (⟨⊥, inferInstance⟩ : PrimeSpectrum
      (MvPolynomial (CoefficientIndex a (2 * b) d) (ZMod 2))) ∉
      (badCoefficients (k := ZMod 2) H a b d).toSet := by
    intro h
    apply hfree
    apply (mem_badCoefficients_iff (k := ZMod 2) H a b d c).mp
    change point c ∈ (badCoefficients (k := ZMod 2) H a b d).toSet
    rwa [point_eq_generic c hc]
  obtain ⟨Δ, hΔ, hvanish⟩ := generic_exclusion_hypersurface
    (badCoefficients (k := ZMod 2) H a b d) hgeneric
  refine ⟨d, hd, Δ, hΔ, ?_⟩
  intro L _ _ c' hΔ' hcopy
  obtain ⟨f⟩ := hcopy
  have hz := hvanish (point c') (point_mem_badCoefficients_of_copy H a b d c' f)
  exact hΔ' hz

end Erdos571Proof.GenericFibers

import Submission.LowerCertificateCopies
import Submission.LowerCertificateCharacteristic

/-!
# An integral obstruction for all rooted families

For each admissible family coloring, weak Nullstellensatz gives a coefficient
obstruction. Their finite product is a *single* nonzero integer polynomial
which lies in the ideal of every admissible witness system. Therefore it
excludes all rooted families after specialization in every characteristic.
-/

open Set Finset MvPolynomial
open scoped BigOperators
open E571LowerTrdeg

namespace E571LowerCertificate

set_option maxHeartbeats 500000

/-- Evaluating an integral-coefficient system at the canonical generic
coefficient tuple agrees with the scalar-extension evaluation used in the
Nullstellensatz theorem. -/
theorem integer_generic_systemEval {C V : Type*}
    (x : V → CoefficientClosure ℤ C) (p : MvPolynomial V (MvPolynomial C ℤ)) :
    letI : Algebra ℤ (CoefficientClosure ℤ C) :=
      Ring.toIntAlgebra (CoefficientClosure ℤ C)
    systemEval (integerClosureVariables C) x p =
      MvPolynomial.aeval x
        (MvPolynomial.map (algebraMap (MvPolynomial C ℤ) (CoefficientFraction ℤ C)) p) := by
  letI : Algebra ℤ (CoefficientClosure ℤ C) := Ring.toIntAlgebra _
  let A := MvPolynomial C ℤ
  let K := CoefficientFraction ℤ C
  let L := CoefficientClosure ℤ C
  have hc : (MvPolynomial.aeval (integerClosureVariables C)).toRingHom =
      (algebraMap K L).comp (algebraMap A K) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [A, K, L]
    · intro i
      simp [integerClosureVariables, integerGenericVariables, A, K, L, Function.comp_def]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  change MvPolynomial.eval₂ (MvPolynomial.aeval (integerClosureVariables C)).toRingHom x p =
    MvPolynomial.eval₂ ((algebraMap K L).comp (algebraMap A K)) x p
  rw [hc]

/-- Over any field, a forbidden rooted family gives no solution of the
corresponding admissibly colored witness system. -/
theorem witness_system_no_solution_of_no_family
    {W K : Type*} [Fintype W] [DecidableEq W] [Field K]
    (G : SimpleGraph W) (U : Finset W) (b d P : ℕ) (colors : FamilyColor W P)
    (hcolors : FamilyColor.Admissible G U colors) (c : CoeffIndex U b d → K)
    (hno : ∀ (root : W → Tagged b K) (f : Fin P → (W ↪ Tagged b K)),
      Function.Injective f → (∀ i, f i ∈ rootedCopySet G U b d c root) → False) :
    ∀ x : WitnessVar W b P colors → K,
      ∃ e, systemEval c x (witnessEqs G U b d P colors e) ≠ 0 := by
  intro x
  by_contra hn
  push Not at hn
  obtain ⟨root, f, hinj, hf⟩ := witness_solution_gives_family G U b d P colors hcolors c x hn
  exact hno root f hinj (fun i => (hf i).1)

/-- A system-evaluation version of the integral denominator-clearing theorem. -/
theorem integer_generic_certificate_from_systemEval {C V E : Type*} [Finite V]
    (eqs : E → MvPolynomial V (MvPolynomial C ℤ))
    (hno : letI : Algebra ℤ (CoefficientClosure ℤ C) :=
        Ring.toIntAlgebra (CoefficientClosure ℤ C)
      ∀ x : V → CoefficientClosure ℤ C,
        ∃ e, systemEval (integerClosureVariables C) x (eqs e) ≠ 0) :
    ∃ Δ : MvPolynomial C ℤ, Δ ≠ 0 ∧ MvPolynomial.C Δ ∈ Ideal.span (Set.range eqs) := by
  apply generic_no_solution_certificate eqs
  intro x
  obtain ⟨e, he⟩ := hno x
  refine ⟨e, ?_⟩
  exact fun h => he ((integer_generic_systemEval x (eqs e)).trans h)

/-- For every admissible coloring of a forbidden generic family there is an
integral coefficient polynomial in the ideal of that explicit colored
witness system. -/
theorem colored_witness_certificate_of_generic
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (b d P : ℕ) (colors : FamilyColor W P)
    (hcolors : FamilyColor.Admissible G U colors)
    (hno : ∀ (root : W → Tagged b (CoefficientClosure ℤ (CoeffIndex U b d)))
      (f : Fin P → (W ↪ Tagged b (CoefficientClosure ℤ (CoeffIndex U b d)))),
      Function.Injective f →
        (∀ i, f i ∈ rootedCopySet G U b d (integerClosureVariables _) root) → False) :
    ∃ Δ : MvPolynomial (CoeffIndex U b d) ℤ, Δ ≠ 0 ∧
      MvPolynomial.C Δ ∈ Ideal.span (Set.range (witnessEqs G U b d P colors)) := by
  classical
  apply integer_generic_certificate_from_systemEval (witnessEqs G U b d P colors)
  exact witness_system_no_solution_of_no_family G U b d P colors hcolors
    (integerClosureVariables (CoeffIndex U b d)) hno

/-- One nonzero polynomial simultaneously belongs to the ideals of every
admissible coloring's witness system.  This is stronger than a separate
certificate per coloring. -/
theorem common_witness_certificate_of_generic
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (b d P : ℕ)
    (hno : ∀ (root : W → Tagged b (CoefficientClosure ℤ (CoeffIndex U b d)))
      (f : Fin P → (W ↪ Tagged b (CoefficientClosure ℤ (CoeffIndex U b d)))),
      Function.Injective f →
        (∀ i, f i ∈ rootedCopySet G U b d (integerClosureVariables _) root) → False) :
    ∃ Δ : MvPolynomial (CoeffIndex U b d) ℤ, Δ ≠ 0 ∧
      ∀ colors : FamilyColor W P, FamilyColor.Admissible G U colors →
        MvPolynomial.C Δ ∈ Ideal.span (Set.range (witnessEqs G U b d P colors)) := by
  classical
  let GoodColor := {colors : FamilyColor W P // FamilyColor.Admissible G U colors}
  have hex : ∀ colors : GoodColor, ∃ Δ : MvPolynomial (CoeffIndex U b d) ℤ,
      Δ ≠ 0 ∧ MvPolynomial.C Δ ∈
        Ideal.span (Set.range (witnessEqs G U b d P colors.val)) := by
    intro colors
    exact colored_witness_certificate_of_generic G U b d P colors.val colors.property hno
  choose δ hδ using hex
  let Δ : MvPolynomial (CoeffIndex U b d) ℤ := ∏ colors : GoodColor, δ colors
  have hΔ : Δ ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun colors _ => (hδ colors).1)
  refine ⟨Δ, hΔ, ?_⟩
  intro colors hcolors
  let c : GoodColor := ⟨colors, hcolors⟩
  have hdvd : δ c ∣ Δ := Finset.dvd_prod_of_mem δ (Finset.mem_univ c)
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, map_mul]
  exact Ideal.mul_mem_right _ _ (hδ c).2

/-- A common ideal certificate forbids every family in every field at every
coefficient tuple where the certificate does not vanish. -/
theorem common_certificate_forbids_rooted_family
    {W K : Type*} [Fintype W] [DecidableEq W] [Field K]
    (G : SimpleGraph W) (U : Finset W) (b d P : ℕ)
    (Δ : MvPolynomial (CoeffIndex U b d) ℤ)
    (hcert : ∀ colors : FamilyColor W P, FamilyColor.Admissible G U colors →
      MvPolynomial.C Δ ∈ Ideal.span (Set.range (witnessEqs G U b d P colors)))
    (c : CoeffIndex U b d → K) (hc : MvPolynomial.aeval c Δ ≠ 0)
    (root : W → Tagged b K) (f : Fin P → (W ↪ Tagged b K))
    (hinj : Function.Injective f) (hf : ∀ i, f i ∈ rootedCopySet G U b d c root) : False := by
  obtain ⟨colors, hcolors, x, hx⟩ := rooted_family_has_witness G U b d P c root f hinj hf
  exact hc (certificate_vanishes (witnessEqs G U b d P colors) Δ (hcert colors hcolors) c x hx)

open Classical in
/-- The non-effective generic bound produces one integral coefficient
polynomial and a common ideal certificate for all admissible colorings.
The same witness size works over every field and every root tuple. -/
theorem generic_host_integer_certificate
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b d : ℕ) (hb : G.edgeFinset.card = b)
    (hdegree : (b * (rootIndices U).card + 1) * b ≤ d + 1) :
    ∃ (P : ℕ) (Δ : MvPolynomial (CoeffIndex U b d) ℤ), Δ ≠ 0 ∧
      (∀ colors : FamilyColor W P, FamilyColor.Admissible G U colors →
        MvPolynomial.C Δ ∈ Ideal.span (Set.range (witnessEqs G U b d P colors))) ∧
      ∀ (K : Type*) [Field K] (c : CoeffIndex U b d → K),
        MvPolynomial.aeval c Δ ≠ 0 →
          ∀ (root : W → Tagged b K) (f : Fin P → (W ↪ Tagged b K)),
            Function.Injective f → (∀ i, f i ∈ rootedCopySet G U b d c root) → False := by
  obtain ⟨P, hP⟩ := generic_host_no_large_rooted_family (F := ℚ) G U hbalanced b d hb
    (integerClosureVariables (CoeffIndex U b d))
    (integerClosureVariables_independent (CoeffIndex U b d)) hdegree
  obtain ⟨Δ, hΔ, hcert⟩ := common_witness_certificate_of_generic G U b d P hP
  refine ⟨P, Δ, hΔ, hcert, ?_⟩
  intro K _ c hc root f hinj hf
  exact common_certificate_forbids_rooted_family G U b d P Δ hcert c hc root f hinj hf

#print axioms integer_generic_systemEval
#print axioms witness_system_no_solution_of_no_family
#print axioms integer_generic_certificate_from_systemEval
#print axioms colored_witness_certificate_of_generic
#print axioms common_witness_certificate_of_generic
#print axioms common_certificate_forbids_rooted_family
#print axioms generic_host_integer_certificate

end E571LowerCertificate

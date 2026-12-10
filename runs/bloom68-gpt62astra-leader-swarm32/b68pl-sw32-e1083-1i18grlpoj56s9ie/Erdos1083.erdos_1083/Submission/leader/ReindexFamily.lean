import Submission.CommonDegree
import Submission.FamilyCharge

/-!
# Reindexing an ordinary isolated-family Hilbert bound

A change of coordinates transports the *chosen* finite set of minimal primes,
its degree sum, and the Hilbert function of its intersection. In particular a
bound on bounded presentations in `Fin (Fintype.card σ)` variables suffices
for the presentation interface in `FamilyCharge`. The transport itself does
not require the field to be infinite.
-/

namespace Erdos1083
open MvPolynomial

variable {K σ τ : Type*} [Field K]

/-- A filtered equivalence preserves the set of upper Hilbert coefficients,
so it preserves its infimum, even without a degree witness. -/
theorem Affine.degree_eq_of_filteredEquiv (e : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (he : ∀ p, (e p).totalDegree = p.totalDegree) (I : Ideal (MvPolynomial σ K)) :
    degree I = degree (I.map e.toRingEquiv) := by
  simp only [degree, Upper, ← dim_eq_of_equiv e I, ← hilb_eq_of_filteredEquiv e he I]

namespace ProjectedCharge

namespace IsolatedFamilyLower

private theorem map_minimal {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {I P : Ideal R} (h : P ∈ I.minimalPrimes) : P.map e ∈ (I.map e).minimalPrimes := by
  change P.map (e : R →+* S) ∈ (I.map (e : R →+* S)).minimalPrimes
  rw [Ideal.minimalPrimes_map_of_surjective e.surjective, RingHom.ker_coe_equiv, sup_bot_eq]
  exact Set.mem_image_of_mem _ h

variable [Fintype σ] [Fintype τ]

private theorem of_map (e : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (he : ∀ p, (e p).totalDegree = p.totalDegree) (hc : Fintype.card σ = Fintype.card τ)
    (I : Ideal (MvPolynomial σ K)) (L : ℕ) :
    IsolatedFamilyLower (I.map e.toRingEquiv) L → IsolatedFamilyLower I L := by
  intro h U r n hU
  let m := e.toRingEquiv.idealComapOrderIso.symm.toEquiv.toEmbedding
  have hU' : ∀ q ∈ U.map m, q ∈ (I.map e.toRingEquiv).minimalPrimes ∧ Affine.dim K q = r := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    exact ⟨map_minimal _ (hU p hp).1, (Affine.dim_eq_of_equiv e p).symm.trans (hU p hp).2⟩
  have hdeg (p) : Affine.degree (m p) = Affine.degree p :=
    (Affine.degree_eq_of_filteredEquiv e he p).symm
  have hInf : (⨅ p : U, p.val).map e.toRingEquiv = ⨅ q : U.map m, q.val := calc
    _ = (⨅ p : U, p.val).comap e.toRingEquiv.symm := Ideal.map_comap_of_equiv _
    _ = ⨅ p : U, p.val.comap e.toRingEquiv.symm := Ideal.comap_iInf _ _
    _ = ⨅ p : U, m p.val := by simp only [Ideal.comap_symm]; rfl
    _ = _ := (Finset.equivMap m U).iInf_comp (g := Subtype.val)
  rw [Affine.hilb_eq_of_filteredEquiv e he, hInf, hc]
  simpa only [Finset.sum_map, hdeg] using h (U.map m) r n hU'

/-- The isolated-family predicate is unchanged under a filtered algebra equivalence
of the ambient rings. The ideals need not be prime or radical. -/
theorem iff_of_filteredEquiv (e : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (he : ∀ p, (e p).totalDegree = p.totalDegree) (I : Ideal (MvPolynomial σ K)) (L : ℕ) :
    IsolatedFamilyLower I L ↔ IsolatedFamilyLower (I.map e.toRingEquiv) L := by
  have hc : Fintype.card σ = Fintype.card τ := by
    simpa only [MvPolynomial.trdeg_of_isDomain, Cardinal.toNat_lift, Cardinal.mk_toNat_eq_card]
      using congrArg Cardinal.toNat e.lift_trdeg_eq
  refine ⟨?_, of_map e he hc I L⟩
  intro h
  apply of_map e.symm (fun p => by simpa only [e.apply_symm_apply] using (he (e.symm p)).symm)
    hc.symm
  have hI : (I.map e.toRingEquiv).map e.symm.toRingEquiv = I := Ideal.map_of_equiv e.toRingEquiv
  rwa [hI]

/-- Rename the variables without changing the family estimate or its schedule. -/
theorem renameEquiv_iff (e : σ ≃ τ) (I : Ideal (MvPolynomial σ K)) (L : ℕ) :
    IsolatedFamilyLower I L ↔ IsolatedFamilyLower (I.map (renameEquiv K e).toRingEquiv) L :=
  iff_of_filteredEquiv (renameEquiv K e) (totalDegree_renameEquiv e) I L

/-- A family bound for all bounded finite presentations in canonical coordinates
applies to every bounded finite presentation in `σ` coordinates. The equation
degree bound `D` and the Hilbert schedule `L` may be chosen independently. -/
theorem of_fin_presentation {D L : ℕ}
    (hfin : ∀ S : Finset (MvPolynomial (Fin (Fintype.card σ)) K),
      (∀ p ∈ S, p.totalDegree ≤ D) →
      IsolatedFamilyLower (Ideal.span (S : Set (MvPolynomial (Fin (Fintype.card σ)) K))) L)
    (T : Finset (MvPolynomial σ K)) (hT : ∀ p ∈ T, p.totalDegree ≤ D) :
    IsolatedFamilyLower (Ideal.span (T : Set (MvPolynomial σ K))) L := by
  let E := Fintype.equivFin σ
  let e := renameEquiv K E
  let S := T.map e.toEquiv.toEmbedding
  have hS : ∀ q ∈ S, q.totalDegree ≤ D := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    exact (totalDegree_renameEquiv E p).trans_le (hT p hp)
  apply (renameEquiv_iff E _ L).mpr
  have hset : (S : Set _) = e.toRingEquiv '' (T : Set _) := Finset.coe_map _ _
  rw [Ideal.map_span, ← hset]
  exact hfin S hS

end IsolatedFamilyLower

/-- Apply the canonical bound to the bounded kernel ideal used by the charge theorem. -/
theorem familyLower_of_fin_presentation [Fintype σ] {B : Type*} [CommRing B] [Algebra K B]
    (φ : MvPolynomial σ K →ₐ[K] B) (D : ℕ)
    (hfin : ∀ S : Finset (MvPolynomial (Fin (Fintype.card σ)) K), (∀ p ∈ S, p.totalDegree ≤ D) →
      IsolatedFamilyLower (Ideal.span (S : Set (MvPolynomial (Fin (Fintype.card σ)) K))) D) :
    IsolatedFamilyLower (BaseSupport.baseIdeal φ D) D :=
  familyLower_of_presentation φ D (IsolatedFamilyLower.of_fin_presentation hfin)

/-- The ordinary degree-witness argument to `kummerCylinderD`, both for `σ = V`
and for `σ = V ⊕ H`. Only the witness, not the reindexing, uses infinitude. -/
theorem ordinaryDegreeWitness (K σ : Type*) [Field K] [Infinite K] [Finite σ]
    (P : Ideal (MvPolynomial σ K)) (hP : P.IsPrime) : ∃ d, Affine.HasDegree P d :=
  letI := hP
  ⟨Affine.degree P, Affine.hasDegree_of_prime P⟩

end ProjectedCharge
end Erdos1083

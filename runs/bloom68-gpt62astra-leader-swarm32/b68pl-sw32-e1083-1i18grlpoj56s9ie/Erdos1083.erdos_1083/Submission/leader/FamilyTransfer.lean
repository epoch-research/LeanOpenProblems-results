import Submission.CommonDegree

/-!
# Transfer of an isolated-component Hilbert bound under finite variable changes

The intersection in the filtered Hilbert function may involve a chosen subfamily of
the minimal primes.  We reindex this exact family, rather than replacing it by the
possibly larger family of all primes in the same dimension.
-/
namespace Erdos1083.FamilyInterpolation
open Erdos1083.Affine BezoutCut MvPolynomial

variable {K σ τ γ : Type*} [Field K] [Infinite K]

/-- Equivalent polynomial presentations send precisely the selected minimal components
to corresponding isolated components. -/
theorem map_mem_minimalPrimes {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {I P : Ideal R} (h : P ∈ I.minimalPrimes) : P.map e ∈ (I.map e).minimalPrimes := by
  change P.map e.toRingHom ∈ (I.map e.toRingHom).minimalPrimes
  rw [Ideal.minimalPrimes_map_of_surjective e.surjective, (RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective, sup_bot_eq]
  exact Set.mem_image_of_mem _ h

/-- When a finite family of ideals is transported via a ring equivalence, its
intersection is transported by the same map. -/
theorem map_iInf_family {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (U : Finset (Ideal R)) [DecidableEq (Ideal S)] :
    (⨅ Q : U, Q.val).map e = ⨅ Q : U.image (Ideal.map e), Q.val := by
  let O := e.idealComapOrderIso.symm
  have H (q : Ideal R) : O q = q.map e := e.idealComapOrderIso_symm_apply _
  rw [← H, O.map_iInf]
  apply le_antisymm
  · refine le_iInf fun q => ?_
    obtain ⟨p,hp,e'⟩ := Finset.mem_image.mp q.property
    rw [← e']
    exact (iInf_le (fun t : U => O t.val) (⟨p,hp⟩ : U)).trans_eq (H p)
  · refine le_iInf fun p => ?_
    exact (iInf_le _ (⟨p.val.map e, Finset.mem_image_of_mem _ p.property⟩ : U.image (Ideal.map e))).trans_eq (H p.val).symm

/-- Canonical affine degree of a prime is invariant under a degree-preserving
change of variables. -/
theorem degree_map_eq [Finite σ] (e : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (he : ∀ p, (e p).totalDegree = p.totalDegree) (P : Ideal (MvPolynomial σ K)) [P.IsPrime] :
    degree (P.map e.toRingEquiv) = degree P :=
  degree_eq_of_bounds ((hasDegree_iff_of_filteredEquiv e he P).1 (hasDegree_of_prime P))

/-- The full statement of the family-lower estimate over `Fin (card σ)` implies it over `σ`.
The variables and the minimal components are both allowed to live in different universes. -/
theorem hilb_family_lower_of_fin [Fintype σ] [Fintype γ] {r D : ℕ}
    (hfin : ∀ (f : γ → MvPolynomial (Fin (Fintype.card σ)) K), (∀ i, (f i).totalDegree ≤ D) →
      ∀ U : Finset (Ideal (MvPolynomial (Fin (Fintype.card σ)) K)),
      (∀ q ∈ U, q ∈ (Ideal.span (Set.range f)).minimalPrimes ∧ dim K q = r) →
      ∀ n, (∑ q ∈ U, degree q) * (n+r).choose r ≤
        hilb (⨅ q : U, q.val) (Fintype.card σ * D+n))
    (f : γ → MvPolynomial σ K) (hD : ∀ i, (f i).totalDegree ≤ D) (U : Finset (Ideal (MvPolynomial σ K)))
    (hU : ∀ q ∈ U, q ∈ (Ideal.span (Set.range f)).minimalPrimes ∧ dim K q = r) (n : ℕ) :
    (∑ q ∈ U, degree q) * (n+r).choose r ≤ hilb (⨅ q : U, q.val) (Fintype.card σ * D+n) := by
  classical
  let E := Fintype.equivFin σ
  let e := renameEquiv K E
  let pmap : Ideal (MvPolynomial σ K) → Ideal (MvPolynomial (Fin (Fintype.card σ)) K) := Ideal.map e.toRingEquiv
  let T := U.image pmap
  have hold (q : Ideal (MvPolynomial σ K)) (hq : q ∈ U) := (hU q hq).1
  have hnew (q) (hq : q ∈ T) : q ∈ (Ideal.span (Set.range (e ∘ f))).minimalPrimes ∧ dim K q = r := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    constructor
    · have H := map_mem_minimalPrimes e.toRingEquiv (hold p hp)
      rw [Ideal.map_span] at H
      rw [Set.range_comp]
      exact H
    · exact (dim_eq_of_equiv e p).symm.trans (hU p hp).2
  have he (p) : (e p).totalDegree = p.totalDegree := totalDegree_renameEquiv E p
  have HH := hfin (e ∘ f) (fun i => (he (f i)).trans_le (hD i)) T hnew n
  have hin : Function.Injective pmap := by
    intro p q h
    have hh := congrArg (Ideal.comap e.toRingEquiv) h
    simpa only [pmap, Ideal.comap_map_of_bijective e.toRingEquiv e.bijective] using hh
  have hdeg (p : Ideal (MvPolynomial σ K)) (hp : p ∈ U) : degree (pmap p) = degree p := by
    have := (hold p hp).isPrime
    exact degree_map_eq e he p
  rw [show (∑ q ∈ T, degree q) = ∑ p ∈ U, degree p by rw [Finset.sum_image hin.injOn]; exact Finset.sum_congr rfl hdeg] at HH
  rw [hilb_eq_of_filteredEquiv e he, map_iInf_family]
  exact HH

end Erdos1083.FamilyInterpolation

#print axioms Erdos1083.FamilyInterpolation.hilb_family_lower_of_fin

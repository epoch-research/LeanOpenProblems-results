import Submission.Proof.FF.Adic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# The zero fibre of a rational parameter

On the normalization of the chart `k[X]` with `X ↦ z`, the zeros are exactly the
adic places of primes above `(X)`. Their orders are the ramification indices. The
closedness of `k` kills the inertia factors in mathlib's fundamental identity.
The chart lemma is separated from the construction of the normalization.
-/

namespace Audit104.Height
open Polynomial IsDedekindDomain
noncomputable section

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem aeval_mem_integers (P : Place k F) {z : F} (hz : z ∈ P.integers) (r : k[X]) :
    aeval z r ∈ P.integers := by
  let O : Subalgebra k F := ⟨P.integers.toSubring.toSubsemiring, P.algebraMap_mem_integers⟩
  have h : Algebra.adjoin k {z} ≤ O := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hz)
  exact h (aeval_mem_adjoin_singleton k z)

/-- The finite set of zeros on an integral chart, and its sharp multiplicity count. -/
theorem zeroFiber_of_chart [IsAlgClosed k] [Algebra k[X] F]
    (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra k[X] S] [Algebra S F]
    [IsFractionRing S F] [Algebra k S] [IsScalarTower k S F] [IsScalarTower k[X] S F]
    [Module.Finite k[X] S] [Module.IsTorsionFree k[X] S]
    (z : F) (heval : ∀ r : k[X], algebraMap k[X] F r = aeval z r) :
    ∃ s : Finset (Place k F), (∀ P, P ∈ s ↔ 0 < P.ord z) ∧
      ∑ P ∈ s, P.ord z = (Module.finrank k[X] S : ℤ) := by
  classical
  let p : Ideal k[X] := Ideal.span {X}
  have hpmax : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  have hp0 : p ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr X_ne_zero
  have : Algebra.IsIntegral k[X] S := Algebra.IsIntegral.of_finite _ _
  let : Fintype (p.primesOver S) := (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  let a := algebraMap k[X] S X
  have ha : a ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k[X] S)).mpr X_ne_zero
  have haz : algebraMap S F a = z := by
    rw [← IsScalarTower.algebraMap_apply, heval, aeval_X]
  let J (q : p.primesOver S) : HeightOneSpectrum S :=
    ⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver hp0 q.2⟩
  let E : p.primesOver S ↪ Place k F :=
    ⟨fun q ↦ Place.ofPrime k F (J q), fun q r h ↦
      Subtype.ext (congrArg HeightOneSpectrum.asIdeal (Place.ofPrime_injective k F h))⟩
  refine ⟨Finset.univ.map E, fun P ↦ ?_, ?_⟩
  · constructor
    · intro h
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp h
      rw [← haz]
      apply (Place.ord_algebraMap_adic_pos_iff_mem k F (p := J q) ha).mpr
      change X ∈ q.1.under k[X]
      rw [← Ideal.over_def q.1 p]
      exact Ideal.subset_span (Set.mem_singleton _)
    · intro hpos
      -- Integrality puts the entire normalization inside the valuation ring.
      have hS (b : S) : P.valuation (algebraMap S F b) ≤ 1 := by
        apply P.mem_integers_iff.mp
        apply P.mem_integers_of_isIntegral (R := k[X])
        · intro r
          rw [heval]
          exact aeval_mem_integers P (P.mem_integers_iff_ord_nonneg.mpr hpos.le) r
        · exact (Algebra.IsIntegral.isIntegral (R := k[X]) b).map (IsScalarTower.toAlgHom k[X] S F)
      let Q := Valuation.centerIdeal S P.valuation hS
      have hQ : Q.IsPrime := Valuation.isPrime_centerIdeal hS
      have hmem : a ∈ Q := by
        rw [Valuation.mem_centerIdeal, haz]
        exact (P.valuation_lt_one_iff_ord_pos (fun h ↦ by simp [h] at hpos)).mpr hpos
      have hQp : Q.LiesOver p := ⟨hpmax.eq_of_le (Q.comap_isPrime _).ne_top
        ((Ideal.span_singleton_le_iff_mem _).mpr hmem)⟩
      let q : p.primesOver S := ⟨Q, hQ, hQp⟩
      refine Finset.mem_map.mpr ⟨q, Finset.mem_univ _, Place.ext ?_⟩
      exact Valuation.eq_valuation_of_forall_mem_asIdeal_iff P.valuation_surjective hS
        (fun _ ↦ Valuation.mem_centerIdeal (hR := hS))
  · rw [Finset.sum_map]
    have hmap : p.map (algebraMap k[X] S) = Ideal.span {a} := by
      simp only [p, Ideal.map_span, Set.image_singleton, a]
    have hm0 : p.map (algebraMap k[X] S) ≠ ⊥ := by rwa [hmap, ne_eq, Ideal.span_singleton_eq_bot]
    have he (q : p.primesOver S) : (E q).ord z = q.1.ramificationIdx k[X] := by
      rw [← haz, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p q.1 hm0, hmap]
      exact Place.ord_algebraMap_adic k F (p := J q) ha
    let : Field (k[X] ⧸ p) := Ideal.Quotient.field p
    have hclosed : IsAlgClosed (k[X] ⧸ p) := by
      let e : (k[X] ⧸ p) ≃ₐ[k] k :=
        (Ideal.quotientEquivAlgOfEq k (show p = Ideal.span {X - C (0 : k)} by simp [p])).trans
          (quotientSpanXSubCAlgEquiv 0)
      exact IsAlgClosed.of_ringEquiv k _ e.symm.toRingEquiv
    have hf (q : p.primesOver S) : q.1.inertiaDeg k[X] = 1 := by
      have : q.1.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q.1 p
      rw [Ideal.inertiaDeg_eq_of_isMaximal p q.1, Algebra.finrank_eq_one_iff_bijective_algebraMap]
      have : Module.Finite (k[X] ⧸ p) (S ⧸ q.1) := Module.Finite.of_restrictScalars_finite k[X] _ _
      exact IsAlgClosed.algebraMap_bijective_of_isIntegral
    simp_rw [he]
    have h := Ideal.sum_ramification_inertia_eq_finrank p S
    simp_rw [hf, mul_one] at h
    exact_mod_cast h

end
end Audit104.Height

import Submission.Proof.LocalDerivFiber
import Mathlib.RingTheory.Trace.Quotient

/-! # Trace vanishing over one base place

Normalize the *base valuation ring* in the finite separable field extension.
Its height-one primes give actual normalized places. An element strictly small
at every lift belongs to the normalization and is nilpotent on its closed
fiber, so its trace is strictly small downstairs. The same argument applies at
infinity. No comparison of chosen integral bases is needed.
-/

namespace Audit104.DiscBudget
open Height IsDedekindDomain
noncomputable section
variable {k K F : Type*} [Field k] [Field K] [Field F]
  [Algebra k K] [Algebra K F] [Algebra k F] [IsScalarTower k K F]
  [FiniteDimensional K F] [Algebra.IsSeparable K F]

/-- Traces take the radical of the closed fiber into the maximal ideal.
The upstairs hypothesis uses all normalized places above a zero of `z`; taking
`z` to be a base uniformizer makes this a single fiber. -/
theorem trace_lt_one (Q : Place k K) {z : K} (hz : 0 < Q.ord z) {x : F}
    (hx : ∀ P : Place k F, 0 < P.ord (algebraMap K F z) → P.valuation x < 1) :
    Q.valuation (Algebra.trace K F x) < 1 := by
  classical
  have hz₀ : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hvz := (Q.valuation_lt_one_iff_ord_pos hz₀).2 hz
  have : Q.valuation.IsNontrivial := (Q.valuation.isNontrivial_iff_exists_lt_one).2 ⟨z, hz₀, hvz⟩
  let R := Q.integers
  have : IsDiscreteValuationRing R := _root_.Valuation.valuationSubring_isDiscreteValuationRing _
  let : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K F := .of_algebraMap_eq fun _ ↦ rfl
  let S := integralClosure R F
  have : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R K F S
  have : IsFractionRing S F := integralClosure.isFractionRing_of_finite_extension K F
  have : Module.Finite R S := IsIntegralClosure.finite R K F S
  have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (algebraMap_injective_of_field_isFractionRing R S K F)
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite _ _
  let c : k →+* R := (algebraMap k K).codRestrict Q.integers Q.algebraMap_mem_integers
  let : Algebra k S := ((algebraMap R S).comp c).toAlgebra
  have : IsScalarTower k S F := .of_algebraMap_eq fun a ↦ by
    change algebraMap k F a = algebraMap S F (algebraMap R S (c a))
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k K F]; rfl
  let p := IsLocalRing.maximalIdeal R
  let u : R := ⟨z, Q.mem_integers_iff_ord_nonneg.mpr hz.le⟩
  have hu : u ∈ p := (_root_.Valuation.mem_maximalIdeal_iff K Q.valuation).2 hvz
  have hus : algebraMap R S u ≠ 0 := (map_ne_zero_iff _
    (FaithfulSMul.algebraMap_injective R S)).mpr (fun h ↦ hz₀ (congrArg Subtype.val h))
  have he : algebraMap S F (algebraMap R S u) = algebraMap K F z :=
    (IsScalarTower.algebraMap_apply R S F u).symm
  have small (J : HeightOneSpectrum S) : J.valuation F x < 1 := by
    apply hx (Place.ofPrime k F J)
    rw [← he, Place.ord_algebraMap_adic_pos_iff_mem k F hus]
    change u ∈ J.asIdeal.under R
    rwa [IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under R J.asIdeal)]
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F x (fun J ↦ (small J).le)
  have hr : a ∈ (p.map (algebraMap R S)).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro J ⟨hle,hJ⟩
    have hmem := hle (Ideal.mem_map_of_mem _ hu)
    have hJ₀ : J ≠ ⊥ := fun h ↦ hus (h ▸ hmem : algebraMap R S u ∈ (⊥ : Ideal S))
    exact (HeightOneSpectrum.valuation_lt_one_iff_mem (v := ⟨J,hJ,hJ₀⟩) (K := F) a).mp
      (small ⟨J,hJ,hJ₀⟩)
  obtain ⟨n,hn⟩ := hr
  have hnil : IsNilpotent (Ideal.Quotient.mk (p.map (algebraMap R S)) a) :=
    ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩
  have ht : Algebra.intTrace R S a ∈ p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Algebra.trace_quotient_eq_of_isDedekindDomain]
    exact (Algebra.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  rw [← Algebra.algebraMap_intTrace (A := R)]
  exact (_root_.Valuation.mem_maximalIdeal_iff K Q.valuation).1 ht

end
end Audit104.DiscBudget

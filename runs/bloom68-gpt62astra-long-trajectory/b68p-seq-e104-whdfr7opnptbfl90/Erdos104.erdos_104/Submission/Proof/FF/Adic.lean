/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Submission.Proof.FF.Place
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-! The adic comparison and coefficient calculation needed on a single affine chart.
Adapted from TauCeti `RingTheory/DedekindDomain/AdicValuation/Basic` and
`FieldTheory/FunctionField/{Place/Adic,AffineModel/Prime}`. -/

namespace Audit104.Height
open scoped WithZero
open IsDedekindDomain

namespace Valuation
open _root_.Valuation

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]
  {w : _root_.Valuation K ℤᵐ⁰}

variable (R) in
/-- The **centre** on `R` of a valuation `w` of `K` whose valuation ring contains `R`: the ideal
of elements of `R` of positive order, together with zero. It is prime by contraction
from the maximal ideal of the valuation ring. -/
def centerIdeal (w : _root_.Valuation K ℤᵐ⁰) (hR : ∀ r : R, w (algebraMap R K r) ≤ 1) :
    Ideal R :=
  (IsLocalRing.maximalIdeal w.valuationSubring).comap
    ((algebraMap R K).codRestrict w.valuationSubring fun r ↦
      (w.mem_valuationSubring_iff _).mpr (hR r))

/-- An element belongs to the centre ideal exactly when its valuation is strictly below `1`. -/
@[simp]
theorem mem_centerIdeal {r : R} {hR : ∀ r : R, w (algebraMap R K r) ≤ 1} :
    r ∈ centerIdeal R w hR ↔ w (algebraMap R K r) < 1 := by
  rw [centerIdeal, Ideal.mem_comap, w.mem_maximalIdeal_iff]
  rfl

/-- The centre of a valuation bounded by `1` on `R` is a prime ideal of `R`. -/
theorem isPrime_centerIdeal (hR : ∀ r : R, w (algebraMap R K r) ≤ 1) :
    (centerIdeal R w hR).IsPrime :=
  (IsLocalRing.maximalIdeal w.valuationSubring).comap_isPrime _

variable [IsDedekindDomain R] [IsFractionRing R K]

/-- **A normalized valuation of the fraction field of a Dedekind domain `R` that is bounded by `1`
on `R` and of positive value exactly at a height one prime `𝔭` is the adic valuation of `𝔭`.** -/
theorem eq_valuation_of_forall_mem_asIdeal_iff {𝔭 : HeightOneSpectrum R}
    (hw : Function.Surjective w) (hR : ∀ r : R, w (algebraMap R K r) ≤ 1)
    (h𝔭 : ∀ r : R, r ∈ 𝔭.asIdeal ↔ w (algebraMap R K r) < 1) :
    𝔭.valuation K = w := by
  -- On `R` both valuations are bounded by `1` and are `< 1` on the members of `𝔭`, so they take
  -- the value `1` on exactly the same elements of `R`.
  have hone : ∀ r : R, 𝔭.valuation K (algebraMap R K r) = 1 ↔ w (algebraMap R K r) = 1 := by
    intro r
    rw [𝔭.valuation_eq_one_iff_notMem, h𝔭 r]
    exact ⟨fun h ↦ le_antisymm (hR r) (not_lt.mp h), fun h ↦ by simp [h]⟩
  refine eq_of_isEquiv_of_surjective (𝔭.valuation_surjective K) hw
    (isEquiv_iff_val_le_one.mpr fun {x} ↦ ?_)
  obtain ⟨n, d, hnd | hnd⟩ := 𝔭.exists_primeCompl_mul_eq_or_mul_eq x
  · -- `x = n / d` with `d` outside `𝔭`: both valuations of `x` are those of `n`, hence `≤ 1`.
    have hd : 𝔭.valuation K (algebraMap R K (d : R)) = 1 :=
      𝔭.valuation_eq_one_iff_notMem.mpr d.2
    have h₁ : 𝔭.valuation K x = 𝔭.valuation K (algebraMap R K n) := by
      rw [← hnd, map_mul, hd, mul_one]
    have h₂ : w x = w (algebraMap R K n) := by
      rw [← hnd, w.map_mul, (hone (d : R)).mp hd, mul_one]
    exact iff_of_true (h₁ ▸ 𝔭.valuation_le_one n) (h₂ ▸ hR n)
  · -- `x = d / n` with `d` outside `𝔭`: either valuation of `x` is `≤ 1` exactly when the
    -- corresponding valuation of `n` equals `1`.
    have key : ∀ v : _root_.Valuation K ℤᵐ⁰, v (algebraMap R K n) ≤ 1 →
        v (algebraMap R K (d : R)) = 1 → (v x ≤ 1 ↔ v (algebraMap R K n) = 1) := by
      intro v hvn hvd
      have hx : v x * v (algebraMap R K n) = 1 := by rw [← v.map_mul, hnd, hvd]
      refine ⟨fun hle ↦ ?_, fun hn ↦ le_of_eq (by rwa [hn, mul_one] at hx)⟩
      by_contra hne
      have hlt : v x * v (algebraMap R K n) < 1 :=
        calc v x * v (algebraMap R K n) ≤ 1 * v (algebraMap R K n) := mul_le_mul_left hle _
          _ = v (algebraMap R K n) := one_mul _
          _ < 1 := lt_of_le_of_ne hvn hne
      exact absurd hx hlt.ne
    have hd : 𝔭.valuation K (algebraMap R K (d : R)) = 1 :=
      𝔭.valuation_eq_one_iff_notMem.mpr d.2
    rw [key _ (𝔭.valuation_le_one n) hd, key _ (hR n) ((hone (d : R)).mp hd), hone n]

end Valuation

namespace Place

universe u v w

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  {R : Type w} [CommRing R] [IsDedekindDomain R] [Algebra k R] [Algebra R F]
  [IsScalarTower k R F] [IsFractionRing R F]

variable (k F)

/-- **The place of `F / k` attached to a height one prime `𝔭` of an affine model `R`**: its
valuation is Mathlib's normalized `𝔭`-adic valuation of `F`. Triviality on the constants is the
only thing to check, and it holds because a nonzero constant is a unit of `R` and therefore
avoids `𝔭`. -/
noncomputable def ofPrime (𝔭 : HeightOneSpectrum R) : Place k F where
  valuation := 𝔭.valuation F
  valuation_surjective := 𝔭.valuation_surjective F
  isTrivialOn := ⟨fun c hc ↦ by
    rw [IsScalarTower.algebraMap_apply k R F, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact Ideal.notMem_of_isUnit _ ((isUnit_iff_ne_zero.mpr hc).map (algebraMap k R))⟩

variable (𝔭 : HeightOneSpectrum R)

@[simp]
theorem valuation_ofPrime : (ofPrime k F 𝔭).valuation = 𝔭.valuation F := (rfl)

/-- Distinct height one primes of a model give distinct places. -/
theorem ofPrime_injective : Function.Injective (ofPrime (R := R) k F) := fun 𝔭 𝔮 h ↦
  HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := F)
    (by rw [← valuation_ofPrime k F 𝔭, ← valuation_ofPrime k F 𝔮, h])

variable {p : HeightOneSpectrum R}

/-- An element of `R` has positive order at `ofPrime k F p` exactly when it lies in `p`. -/
theorem ord_algebraMap_adic_pos_iff_mem {r : R} (hr : r ≠ 0) :
    0 < (ofPrime k F p).ord (algebraMap R F r) ↔ r ∈ p.asIdeal := by
  have hr' : algebraMap R F r ≠ 0 := IsFractionRing.to_map_eq_zero_iff.ne.mpr hr
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F), ← valuation_ofPrime k F p,
    (ofPrime k F p).valuation_eq_exp_neg_ord hr', ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

/-- The order of an element of `R` at the place `ofPrime k F p` is the multiplicity of `p` in the
principal ideal it generates. -/
theorem ord_algebraMap_adic {r : R} (hr : r ≠ 0) :
    (ofPrime k F p).ord (algebraMap R F r) = multiplicity p.asIdeal (Ideal.span {r}) := by
  have hr' : algebraMap R F r ≠ 0 := IsFractionRing.to_map_eq_zero_iff.ne.mpr hr
  rw [(ofPrime k F p).ord_eq_iff_valuation_eq_exp_neg hr', valuation_ofPrime,
    HeightOneSpectrum.valuation_of_algebraMap, p.intValuation_eq_exp_neg_multiplicity hr]

end Place
end Audit104.Height

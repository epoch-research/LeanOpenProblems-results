import Mathlib

/-!
Kernel-checked arithmetic used in the support-reservoir proof.  This file
proves only the displayed support and valuation identities, not the full
Ramsey theorem in Erdos172SupportReservoir.md.  Spec.lean is not imported.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

namespace SupportArithmetic172

/-- If both the correcting factor and the sum-cofactor divide a reservoir,
then multiplying them into `U * R^e` does not introduce or remove any prime. -/
theorem support_absorb {U R d u e : ℕ} (hU : U ≠ 0) (hR : R ≠ 0)
    (hd : d ∣ U) (hu : u ∣ U) (he : e ≠ 0) :
    (d * U * R^e * u).primeFactors = (U * R).primeFactors := by
  classical
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hU hd
  have hu0 : u ≠ 0 := ne_zero_of_dvd_ne_zero hU hu
  have hdp : d.primeFactors ⊆ U.primeFactors := Nat.primeFactors_mono hd hU
  have hup : u.primeFactors ⊆ U.primeFactors := Nat.primeFactors_mono hu hU
  rw [Nat.primeFactors_mul (mul_ne_zero (mul_ne_zero hd0 hU) (pow_ne_zero _ hR)) hu0,
      Nat.primeFactors_mul (mul_ne_zero hd0 hU) (pow_ne_zero _ hR),
      Nat.primeFactors_mul hd0 hU, Nat.primeFactors_pow R he,
      Nat.primeFactors_mul hU hR]
  ext p
  simp only [Finset.mem_union]
  constructor
  · rintro (((hpd | hpU) | hpR) | hpu)
    · exact Or.inl (hdp hpd)
    · exact Or.inl hpU
    · exact Or.inr hpR
    · exact Or.inl (hup hpu)
  · rintro (hpU | hpR)
    · exact Or.inl (Or.inl (Or.inr hpU))
    · exact Or.inl (Or.inr hpR)

/-- When the reservoir is coprime to `R`, its factors do not change any
valuation at a prime dividing `R`. -/
theorem valuation_absorb {U R d u e p : ℕ} [Fact (Nat.Prime p)]
    (hU : U ≠ 0) (hR : R ≠ 0) (hcop : U.Coprime R)
    (hd : d ∣ U) (hu : u ∣ U) (hpR : p ∣ R) :
    padicValNat p (d * U * R^e * u) = e * padicValNat p R := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hU hd
  have hu0 : u ≠ 0 := ne_zero_of_dvd_ne_zero hU hu
  have hpU : ¬ p ∣ U := by
    intro hpU'
    have hp1 : p ∣ 1 := by
      have hg := Nat.dvd_gcd hpU' hpR
      simpa [hcop.gcd_eq_one] using hg
    exact (Fact.out : Nat.Prime p).not_dvd_one hp1
  have hpd : ¬ p ∣ d := fun h => hpU (h.trans hd)
  have hpu : ¬ p ∣ u := fun h => hpU (h.trans hu)
  rw [padicValNat.mul (mul_ne_zero (mul_ne_zero hd0 hU) (pow_ne_zero _ hR)) hu0,
      padicValNat.mul (mul_ne_zero hd0 hU) (pow_ne_zero _ hR),
      padicValNat.mul hd0 hU, padicValNat.eq_zero_of_not_dvd hpd,
      padicValNat.eq_zero_of_not_dvd hpU, padicValNat.eq_zero_of_not_dvd hpu,
      padicValNat.pow]
  simp

/-- Prime support of a product of nonzero factors is the union of their supports. -/
theorem support_finset_prod {α : Type*} [DecidableEq α] (F : Finset α) (z : α → ℕ)
    (hz : ∀ i ∈ F, z i ≠ 0) :
    (∏ i ∈ F, z i).primeFactors = F.biUnion (fun i => (z i).primeFactors) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    have hi0 : z i ≠ 0 := hz i (by simp)
    have hF0 : ∀ j ∈ F, z j ≠ 0 := by intro j hj; exact hz j (by simp [hj])
    have hprod : (∏ j ∈ F, z j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hF0
    rw [Finset.prod_insert hi, Nat.primeFactors_mul hi0 hprod, ih hF0]
    simp

/-- A nonempty product of factors with common support has that support. -/
theorem support_product_constant {α : Type*} [DecidableEq α] (F : Finset α)
    (hF : F.Nonempty) (z : α → ℕ) (S : Finset ℕ)
    (hz : ∀ i ∈ F, z i ≠ 0 ∧ (z i).primeFactors = S) :
    (∏ i ∈ F, z i).primeFactors = S := by
  classical
  rw [support_finset_prod F z (fun i hi => (hz i hi).1)]
  ext p
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, hp⟩
    rwa [(hz i hi).2] at hp
  · intro hp
    obtain ⟨i, hi⟩ := hF
    exact ⟨i, hi, by simpa [(hz i hi).2] using hp⟩

/-- The factor `R+1` necessarily introduces a prime outside the support of `R`. -/
theorem next_has_new_prime (R : ℕ) (hR : 2 ≤ R) :
    ∃ p, Nat.Prime p ∧ p ∣ R+1 ∧ ¬ p ∣ R := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show R+1 ≠ 1 by omega)
  refine ⟨p, hp, hpd, ?_⟩
  intro hpR
  have hpd' : p ∣ 1 + R := by simpa [add_comm] using hpd
  have hp1 : p ∣ 1 := (Nat.dvd_add_left hpR).mp hpd'
  exact hp.not_dvd_one hp1

#print axioms support_absorb
#print axioms valuation_absorb
#print axioms support_product_constant
#print axioms next_has_new_prime

end SupportArithmetic172

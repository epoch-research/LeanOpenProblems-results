import Submission.SpectralEffectiveConsequences
import Submission.SpectralZeroSupport

/-!
# Combined bounded-complexity results

This module collects the effective gap, finite collision lists, doubling
consequences, and the exact zero-complexity classification.  It does not prove
or disprove the unrestricted Erdős 1003 conjecture.
-/

namespace Erdos1003.Spectral

/-- The computable bounded-odd-complexity list at complexity zero consists of
exactly the six known power-of-two-totient collisions. -/
theorem effectiveOddOmegaCollisions_zero_exact :
    effectiveOddOmegaCollisions 0 =
      ({1, 3, 15, 255, 65535, 4294967295} : Finset ℕ) := by
  ext n
  rw [mem_effectiveOddOmegaCollisions]
  simp only [Nat.le_zero, collision_oddOmega_zero_exact, Finset.mem_insert,
    Finset.mem_singleton]

/-- For a collision, zero non-Fermat support in the product of neighbors is
exactly equivalent to zero odd-part complexity of the common totient. -/
theorem collision_nonFermat_zero_iff_oddOmega_zero {n : ℕ}
    (hφ : Nat.totient n = Nat.totient (n+1)) :
    (nonFermatSupport (n*(n+1))).card = 0 ↔ oddOmega (Nat.totient n) = 0 := by
  constructor
  · intro hz
    have hn : 0 < n := by
      by_contra! hh
      have heq : n = 0 := by omega
      subst n
      norm_num at hφ
    have hprod : n*(n+1) ≠ 0 := (Nat.mul_pos hn (by omega)).ne'
    have hl : (nonFermatSupport n).card = 0 := by
      have h := Finset.card_le_card
        (nonFermatSupport_subset_of_dvd hprod (dvd_mul_right n (n+1)))
      omega
    have hr : (nonFermatSupport (n+1)).card = 0 := by
      have h := Finset.card_le_card
        (nonFermatSupport_subset_of_dvd hprod (dvd_mul_left (n+1) n))
      omega
    have hlist : n = 1 ∨ n = 3 ∨ n = 15 ∨ n = 255 ∨ n = 65535 ∨ n = 4294967295 := by
      apply (collision_odd_nonFermat_zero_exact n).mp
      refine ⟨hφ, ?_⟩
      rcases Nat.even_or_odd n with he | ho
      · exact Or.inr ⟨he, hr⟩
      · exact Or.inl ⟨ho, hl⟩
    exact ((collision_oddOmega_zero_exact n).mpr hlist).2
  · intro hz
    have hc := collision_nonFermat_count_le hφ
    rw [hz] at hc
    omega

/-- The computable total-support-zero list is also exactly the same six
collisions. -/
theorem effectiveNonFermatCollisions_zero_exact :
    effectiveNonFermatCollisions 0 =
      ({1, 3, 15, 255, 65535, 4294967295} : Finset ℕ) := by
  rw [← effectiveOddOmegaCollisions_zero_exact]
  ext n
  rw [mem_effectiveNonFermatCollisions, mem_effectiveOddOmegaCollisions]
  simp only [Nat.le_zero]
  constructor
  · rintro ⟨hφ, hzero⟩
    exact ⟨hφ, (collision_nonFermat_zero_iff_oddOmega_zero hφ).mp hzero⟩
  · rintro ⟨hφ, hzero⟩
    exact ⟨hφ, (collision_nonFermat_zero_iff_oddOmega_zero hφ).mpr hzero⟩

/-- For fixed part `C = 1`, the effective fixed-part list agrees with the exact
six power-of-two-totient collisions. -/
theorem effectiveFixedPartCollisions_one_exact :
    effectiveFixedPartCollisions 1 =
      ({1, 3, 15, 255, 65535, 4294967295} : Finset ℕ) := by
  rw [← effectiveOddOmegaCollisions_zero_exact]
  ext n
  rw [mem_effectiveFixedPartCollisions, mem_effectiveOddOmegaCollisions]
  simp only [Nat.le_zero, mul_one]
  constructor
  · rintro ⟨hφ, k, hk⟩
    refine ⟨hφ, ?_⟩
    rw [hk, oddOmega_two_pow]
  · rintro ⟨hφ, hzero⟩
    have hn : 0 < n := by
      by_contra! hh
      have heq : n = 0 := by omega
      subst n
      norm_num at hφ
    exact ⟨hφ, (oddOmega_eq_zero_iff_power_two (Nat.totient_pos.mpr hn).ne').mp hzero⟩


end Erdos1003.Spectral

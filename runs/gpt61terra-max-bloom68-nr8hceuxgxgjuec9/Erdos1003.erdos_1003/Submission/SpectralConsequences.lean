import Submission.SpectralFinite

/-!
# Fixed odd parts and doubling families

The finite-complexity theorem gives finiteness for each fixed odd part of the
common totient, and for collisions in each fixed odd-multiple doubling family.
-/

namespace Erdos1003.Spectral

open scoped Nat

/-- The odd-part complexity of any power of two is zero. -/
@[simp] theorem oddOmega_two_pow (k : ℕ) : oddOmega (2^k) = 0 := by
  apply (oddOmega_eq_zero_iff_power_two (pow_ne_zero k (by norm_num))).mpr
  exact ⟨k, rfl⟩

/-- For any fixed `C` (oddness is unnecessary), only finitely many collisions
have common totient `2^k * C` for some `k`. -/
theorem collisions_fixed_totient_part_finite (C : ℕ) :
    Set.Finite {n : ℕ | Nat.totient n = Nat.totient (n+1) ∧
      ∃ k : ℕ, Nat.totient n = 2^k * C} := by
  apply (collisions_bounded_oddOmega_finite (oddOmega C)).subset
  intro n hn
  rcases hn with ⟨hφ, k, hk⟩
  have hnpos : 0 < n := by
    by_contra! hz
    have heq : n = 0 := by omega
    subst n
    norm_num at hφ
  have hC : C ≠ 0 := by
    intro hC0
    simp [hC0] at hk
    exact hnpos.ne' hk
  refine ⟨hφ, ?_⟩
  rw [hk, oddOmega_mul (pow_ne_zero k (by norm_num)) hC, oddOmega_two_pow, zero_add]

/-- The common-totient odd-part complexity eventually exceeds every fixed
bound along the collision indices. -/
theorem collision_oddOmega_eventually_gt (M : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, Nat.totient n = Nat.totient (n+1) →
      M < oddOmega (Nat.totient n) := by
  obtain ⟨N, hN⟩ := collisions_separately_bounded M M
  refine ⟨N, ?_⟩
  intro n hn hφ
  by_contra! hΩ
  have hnpos : 0 < n := by
    by_contra! hz
    have heq : n = 0 := by omega
    subst n
    norm_num at hφ
  have hleft := (nonFermat_count_le_oddOmega_totient hnpos).trans hΩ
  have hright := nonFermat_count_le_oddOmega_totient (show 0 < n+1 by omega)
  rw [← hφ] at hright
  have hsmall := hN n hφ hleft (hright.trans hΩ)
  omega

/-- The total non-Fermat support in the two neighbors eventually exceeds any
fixed bound along the collision indices. -/
theorem collision_nonFermat_eventually_gt (B : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, Nat.totient n = Nat.totient (n+1) →
      B < (nonFermatSupport (n*(n+1))).card := by
  have hfin := collisions_bounded_nonFermat_finite B
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N+1, ?_⟩
  intro n hn hφ
  by_contra! hc
  have h := hN ⟨hφ, hc⟩
  omega

/-- The totient along an odd-multiple doubling family. -/
theorem totient_two_pow_mul_odd (m k : ℕ) (hm : Odd m) (hk : 0 < k) :
    Nat.totient (2^k*m) = 2^(k-1) * Nat.totient m := by
  rw [Nat.totient_mul ((Nat.coprime_two_left.mpr hm).pow_left k),
    Nat.totient_prime_pow Nat.prime_two hk]
  simp

/-- For fixed odd `m`, only finitely many positive exponents give a collision
with either positive neighbor of `2^k*m`. -/
theorem doubling_collisions_finite (m : ℕ) (hm : Odd m) :
    Set.Finite {k : ℕ | 0 < k ∧
      (Nat.totient (2^k*m) = Nat.totient (2^k*m+1) ∨
       (0 < 2^k*m-1 ∧ Nat.totient (2^k*m) = Nat.totient (2^k*m-1)))} := by
  let S : Set ℕ := {n | Nat.totient n = Nat.totient (n+1) ∧
    ∃ j : ℕ, Nat.totient n = 2^j * Nat.totient m}
  have hS : S.Finite := collisions_fixed_totient_part_finite (Nat.totient m)
  have hfinite : (S ∪ (fun n : ℕ => n+1) '' S).Finite := hS.union (hS.image _)
  have hinj : Function.Injective (fun k : ℕ => 2^k*m) := by
    intro a b hab
    apply Nat.pow_right_injective (by norm_num : 2 ≤ (2:ℕ))
    exact Nat.mul_right_cancel hm.pos hab
  have hpre := hfinite.preimage hinj.injOn
  apply hpre.subset
  intro k hk
  rcases hk with ⟨hkpos, hplus | ⟨_, hminus⟩⟩
  · left
    exact ⟨hplus, ⟨k-1, totient_two_pow_mul_odd m k hm hkpos⟩⟩
  · right
    have hEpos : 0 < 2^k*m := Nat.mul_pos (Nat.two_pow_pos k) hm.pos
    have hEeq : 2^k*m-1+1 = 2^k*m := Nat.sub_add_cancel (by omega)
    refine ⟨2^k*m-1, ?_, hEeq⟩
    refine ⟨?_, ⟨k-1, hminus.symm.trans (totient_two_pow_mul_odd m k hm hkpos)⟩⟩
    simpa [hEeq] using hminus.symm

end Erdos1003.Spectral

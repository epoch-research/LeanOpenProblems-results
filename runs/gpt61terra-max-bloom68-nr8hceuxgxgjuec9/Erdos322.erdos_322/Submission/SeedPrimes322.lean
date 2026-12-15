import Submission.SeededLayers322

/-!
# Euclid's supply of nonsingular seeds

For every exponent `r + 2`, the primes supporting a seed are unbounded.
The proof uses prime divisors of `1 + ((r+2)*N!)^(r+2)`, not Dirichlet.
-/

open Finset
open scoped BigOperators

namespace Polylog322

/-- Every bound is exceeded by a prime that supplies a nonsingular seed.
The seed is `(1, M % p, 0, ..., 0)` for `M = (r+2)*N!`. -/
theorem exists_seed_prime_above (r N : ℕ) :
    ∃ p : ℕ, N < p ∧ Nonempty (Seed p r) := by
  let M : ℕ := (r + 2) * N.factorial
  have hM : 0 < M := by dsimp [M]; positivity
  have hpow : 0 < M ^ (r + 2) := pow_pos hM _
  obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd (n := 1 + M ^ (r + 2)) (by omega)
  have hnotM : ¬ p ∣ M := by
    intro h
    have hpowdiv : p ∣ M ^ (r + 2) := dvd_pow h (by omega)
    have hone : p ∣ 1 := by
      have hd := Nat.dvd_sub hpdiv hpowdiv
      simpa using hd
    exact hp.not_dvd_one hone
  have hnotk : ¬ p ∣ r + 2 := by
    intro h
    apply hnotM
    exact h.trans (by dsimp [M]; exact dvd_mul_right (r + 2) N.factorial)
  have hN : N < p := by
    by_contra h
    have hfac : p ∣ N.factorial := Nat.dvd_factorial hp.pos (by omega)
    apply hnotM
    exact hfac.trans (by dsimp [M]; exact dvd_mul_left N.factorial (r + 2))
  let tail : Fin (r + 1) → ℕ := Fin.cons (M % p) (fun _ ↦ 0)
  have htail : ∀ i, tail i < p := by
    intro i
    refine Fin.cases ?_ (fun _ ↦ ?_) i
    · simpa [tail] using Nat.mod_lt M hp.pos
    · simpa [tail] using hp.pos
  have hsum : ∑ i, (tail i) ^ (r + 2) = (M % p) ^ (r + 2) := by
    rw [Fin.sum_univ_succ]
    simp [tail]
  have hz : p ∣ 1 + ∑ i, (tail i) ^ (r + 2) := by
    rw [hsum]
    apply Nat.modEq_zero_iff_dvd.mp
    exact ((Nat.mod_modEq M p).pow (r + 2) |>.add_left 1).trans
      (Nat.modEq_zero_iff_dvd.mpr hpdiv)
  exact ⟨p, hN, ⟨⟨hp, hnotk, tail, htail, hz⟩⟩⟩

/-- The set of primes having a suitable seed is infinite. -/
theorem infinite_seed_primes (r : ℕ) :
    {p : ℕ | Nonempty (Seed p r)}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p, hp, hs⟩ := exists_seed_prime_above r N
  exact ⟨p, hs, hp⟩

/-- Any prescribed finite number of distinct suitable primes can be chosen. -/
theorem exists_seed_family (r s : ℕ) :
    ∃ (p : Fin s → ℕ) (_σ : ∀ i, Seed (p i) r), Function.Injective p := by
  let P : ℕ → Prop := fun p ↦ Nonempty (Seed p r)
  have hinf : (Set.ofPred P).Infinite := infinite_seed_primes r
  let p : Fin s → ℕ := fun i ↦ Nat.nth P i.val
  have hp : ∀ i, Nonempty (Seed (p i) r) := fun i ↦ Nat.nth_mem_of_infinite hinf i.val
  classical
  let σ : ∀ i, Seed (p i) r := fun i ↦ Classical.choice (hp i)
  refine ⟨p, σ, ?_⟩
  intro i j hij
  apply Fin.ext
  apply (Nat.nth_injective hinf)
  exact hij

end Polylog322

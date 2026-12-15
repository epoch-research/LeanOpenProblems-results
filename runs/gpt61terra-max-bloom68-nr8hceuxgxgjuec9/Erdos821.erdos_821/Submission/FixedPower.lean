import Submission.Equivalent
import Submission.Spec

/-!
# A fixed-exponent smooth-prime criterion for inverse totients

This file proves a **conditional** fixed-power consequence of a single
shifted-smooth-prime density estimate.  Unlike the all-exponent hypothesis in
`Equivalent.lean`, the input below concerns just one pair of fixed exponents,
with smoothness exponent arbitrarily close to one.  No shifted-prime estimate
is postulated as an axiom: it is an explicit hypothesis to the final theorem.

For an integer `K ≥ 7`, put `T = floor (X^(1/K))`,
`Y = T^(K-5)` and `k = T^(K-4)`.  From at least `T^(K-1)` suitable odd
primes, the already verified finite smooth-product pigeonhole supplies a fiber
of size strictly greater than `T^k`.  Since the output is at most
`(T^(K+1))^k`, this is greater than the output to the power `1/(K+1)`.
-/

namespace Erdos821.FixedPower

open Finset
open Erdos821Necessary Erdos821.Pigeonhole Erdos821Equivalent

/-- A single fixed-exponent shifted-smooth density estimate, required only at
arbitrarily large natural scales.  The smoothness parameter is `(K-6)/K`; its
positive difference from one is `6/K`. -/
def FixedSmoothDensity (K : ℕ) : Prop :=
  ∀ N : ℕ, ∃ X : ℕ, N < X ∧
    (X : ℝ) ^ (1 - 1 / (K : ℝ)) <
      (shiftedSmoothCount X ((X : ℝ) ^ (((K : ℝ) - 6) / (K : ℝ))) : ℝ)

/-- A fixed-parameter capacity and binomial estimate.  This is an unconditional
finite inequality; the prime set is arbitrary. -/
theorem fixed_numerical_pigeonhole_criterion (X T K : ℕ) (P : Finset ℕ)
    (hK : 6 ≤ K) (hT : 2 ≤ T) (hTlarge : 3 * (K + 1) ≤ T)
    (hlo : T ^ K ≤ X) (hhi : X ≤ T ^ (K + 1))
    (hpool : T ^ (K - 1) ≤ P.card) :
    smoothCapacity (T ^ (K - 5)) ((X - 1) / 2) (T ^ (K - 4)) *
        T ^ (T ^ (K - 4)) < 2 * P.card.choose (T ^ (K - 4)) := by
  let Y : ℕ := T ^ (K - 5)
  let k : ℕ := T ^ (K - 4)
  have hkey : k = T * Y := by
    dsimp [k, Y]
    have he : K - 4 = (K - 5) + 1 := by omega
    rw [he, pow_succ]
    exact Nat.mul_comm _ _
  have hkX : k ≤ X := by
    calc
      k ≤ T ^ K := by
        dsimp [k]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ X := hlo
  have hX : 2 ≤ X := by
    have : 2 ≤ k := by
      dsimp [k]
      calc
        2 ≤ T := hT
        _ ≤ T ^ (K - 4) := Nat.le_self_pow (by omega) T
    omega
  have hcap : smoothCapacity Y ((X - 1) / 2) k ≤ T ^ k := by
    have hexp : (K + 1) * (3 * Y) ≤ k := by
      calc
        (K + 1) * (3 * Y) = (3 * (K + 1)) * Y := by ring
        _ ≤ T * Y := Nat.mul_le_mul_right Y hTlarge
        _ = k := hkey.symm
    calc
      smoothCapacity Y ((X - 1) / 2) k ≤ X ^ (3 * Y) :=
        smooth_capacity_le_cube_power X Y k hX hkX
      _ ≤ (T ^ (K + 1)) ^ (3 * Y) := Nat.pow_le_pow_left hhi _
      _ = T ^ ((K + 1) * (3 * Y)) := (pow_mul T (K + 1) (3 * Y)).symm
      _ ≤ T ^ k := Nat.pow_le_pow_right (by omega) hexp
  have hkbound : k ≤ T ^ (K - 2) := by
    dsimp [k]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have htwice : 2 * T ^ (K - 2) ≤ T ^ (K - 1) := by
    calc
      2 * T ^ (K - 2) ≤ T * T ^ (K - 2) := Nat.mul_le_mul_right _ hT
      _ = T ^ (K - 1) := by
        rw [← pow_succ']
        congr 1
        omega
  have hshift : k * T ^ 2 ≤ P.card + 1 - k := by
    have heq : k * T ^ 2 = T ^ (K - 2) := by
      dsimp [k]
      rw [← pow_add]
      congr 1
      omega
    rw [heq]
    omega
  have hkpos : 0 < k := by dsimp [k]; positivity
  have hchoose : T ^ (2 * k) ≤ P.card.choose k := by
    have h := pow_le_choose_of_mul_le hkpos hshift
    rw [← pow_mul] at h
    exact h
  have hchoosepos : 0 < P.card.choose k :=
    (pow_pos (by omega : 0 < T) _).trans_le hchoose
  have hbound : smoothCapacity Y ((X - 1) / 2) k * T ^ k ≤ P.card.choose k := by
    calc
      smoothCapacity Y ((X - 1) / 2) k * T ^ k ≤ T ^ k * T ^ k :=
        Nat.mul_le_mul_right _ hcap
      _ = T ^ (2 * k) := by rw [← pow_add]; congr 1; omega
      _ ≤ P.card.choose k := hchoose
  dsimp [Y, k] at *
  omega

/-- The pigeonhole threshold dominates the desired real power of the largest
possible output. -/
theorem fixed_threshold_dominates (X T K k : ℕ) (hT : 1 ≤ T)
    (hhi : X ≤ T ^ (K + 1)) :
    (((X - 1) ^ k : ℕ) : ℝ) ^ (1 / ((K : ℝ) + 1)) ≤
      ((T ^ k : ℕ) : ℝ) := by
  have hn : (X - 1) ^ k ≤ T ^ ((K + 1) * k) := by
    calc
      (X - 1) ^ k ≤ X ^ k := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      _ ≤ (T ^ (K + 1)) ^ k := Nat.pow_le_pow_left hhi _
      _ = T ^ ((K + 1) * k) := (pow_mul T (K + 1) k).symm
  have hr : (((X - 1) ^ k : ℕ) : ℝ) ≤ (T : ℝ) ^ ((K + 1) * k) := by
    exact_mod_cast hn
  have hK : (K : ℝ) + 1 ≠ 0 := by positivity
  calc
    (((X - 1) ^ k : ℕ) : ℝ) ^ (1 / ((K : ℝ) + 1)) ≤
        ((T : ℝ) ^ ((K + 1) * k)) ^ (1 / ((K : ℝ) + 1)) :=
      Real.rpow_le_rpow (by positivity) hr (by positivity)
    _ = (T : ℝ) ^ ((((K + 1) * k : ℕ) : ℝ) * (1 / ((K : ℝ) + 1))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ T)]
    _ = (T : ℝ) ^ (k : ℝ) := by
      congr 1
      push_cast
      field_simp
    _ = ((T ^ k : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]

/-- A scale-by-scale fixed-power result from a sufficiently large *finite*
pool of smooth shifted primes.  No analytic density hypothesis appears. -/
theorem fixed_power_of_finite_pool (N X T K : ℕ)
    (hK : 6 ≤ K) (hT : 2 ≤ T) (hTlarge : 3 * (K + 1) ≤ T)
    (hTN : N ≤ T) (hlo : T ^ K ≤ X) (hhi : X ≤ T ^ (K + 1))
    (hpool : T ^ (K - 1) < (smoothShiftedPrimes X (T ^ (K - 5))).card) :
    ∃ n > N, (n : ℝ) ^ (1 / ((K : ℝ) + 1)) < (Erdos821.g n : ℝ) := by
  classical
  let Y : ℕ := T ^ (K - 5)
  let k : ℕ := T ^ (K - 4)
  let S : Finset ℕ := smoothShiftedPrimes X Y
  let P : Finset ℕ := S.erase 2
  have hY : 1 ≤ Y := by
    have hpos : 0 < Y := by dsimp [Y]; exact pow_pos (by omega) _
    omega
  have hpcount : T ^ (K - 1) ≤ P.card := by
    have he := Finset.pred_card_le_card_erase (s := S) (a := 2)
    dsimp [S, Y] at he
    dsimp [P, S, Y]
    omega
  have hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ X := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_erase.mp hp).2
    have hpne : p ≠ 2 := (Finset.mem_erase.mp hp).1
    obtain ⟨hprime, hpX, _⟩ := (mem_smoothShiftedPrimes_iff X Y p hY).mp hpS
    exact ⟨hprime, by have := hprime.two_le; omega, hpX⟩
  have hsmooth : ∀ p ∈ P, p - 1 ∈ (Y + 1).smoothNumbers := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_erase.mp hp).2
    have hp' : p ∈ smoothShiftedPrimes X Y := hpS
    simp only [smoothShiftedPrimes, Finset.mem_filter, Finset.mem_range] at hp'
    apply Nat.mem_smoothNumbers_of_primeFactors_subset
    · have := hp'.2.1.two_le
      omega
    · intro q hq
      exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hp'.2.2 q hq))
  have hcrit : smoothCapacity Y ((X - 1) / 2) k * T ^ k < 2 * P.card.choose k := by
    simpa [Y, k] using
      fixed_numerical_pigeonhole_criterion X T K P hK hT hTlarge hlo hhi hpcount
  obtain ⟨n, _, _, _, hnlo, hnhi, hf⟩ :=
    smooth_prime_product_pigeonhole P X Y k (T ^ k) hP hsmooth hcrit
  have hkT : T ≤ k := by
    dsimp [k]
    exact Nat.le_self_pow (by omega) T
  have hnN : N < n := by
    have hn : N < 2 ^ k := (hTN.trans hkT).trans_lt Nat.lt_two_pow_self
    exact hn.trans_le hnlo
  have hthr := fixed_threshold_dominates X T K k (by omega) hhi
  have hpow : (n : ℝ) ^ (1 / ((K : ℝ) + 1)) ≤
      (((X - 1) ^ k : ℕ) : ℝ) ^ (1 / ((K : ℝ) + 1)) := by
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact_mod_cast hnhi
  have hf' : ((T ^ k : ℕ) : ℝ) < (Erdos821.g n : ℝ) := by
    change T ^ k < Erdos821.g n at hf
    exact_mod_cast hf
  exact ⟨n, hnN, (hpow.trans hthr).trans_lt hf'⟩


/-- The slightly smaller real smoothness threshold is dominated by the
integer threshold used by the finite construction. -/
theorem fixed_real_cutoff_le (X T K : ℕ) (hK : 7 ≤ K) (hT : 1 ≤ T)
    (hhi : X ≤ T ^ (K + 1)) :
    (X : ℝ) ^ (((K : ℝ) - 6) / (K : ℝ)) ≤ ((T ^ (K - 5) : ℕ) : ℝ) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have htheta : 0 ≤ ((K : ℝ) - 6) / K := by
    have hKr : (6 : ℝ) ≤ K := by exact_mod_cast (show 6 ≤ K by omega)
    positivity
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hxr : (X : ℝ) ≤ (T : ℝ) ^ (K + 1) := by exact_mod_cast hhi
  have hexp : (((K + 1 : ℕ) : ℝ) * (((K : ℝ) - 6) / K)) ≤
      ((K - 5 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show 5 ≤ K by omega)]
    push_cast
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hKpos).2
    nlinarith
  calc
    (X : ℝ) ^ (((K : ℝ) - 6) / K) ≤
        ((T : ℝ) ^ (K + 1)) ^ (((K : ℝ) - 6) / K) :=
      Real.rpow_le_rpow (by positivity) hxr htheta
    _ = (T : ℝ) ^ (((K + 1 : ℕ) : ℝ) * (((K : ℝ) - 6) / K)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ T)]
    _ ≤ (T : ℝ) ^ ((K - 5 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hTr hexp
    _ = ((T ^ (K - 5) : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]

/-- One fixed shifted-smooth density estimate already yields infinitely many
fibers beating a fixed positive power.  The density estimate remains an
explicit hypothesis; this theorem is not an unconditional sieve result. -/
theorem infinite_g_fixed_power_of_density (K : ℕ) (hK : 7 ≤ K)
    (H : FixedSmoothDensity K) :
    {n : ℕ | (n : ℝ) ^ (1 / ((K : ℝ) + 1)) < (Erdos821.g n : ℝ)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  let B : ℕ := max (N + 1) (max 2 (max (2 ^ K) (3 * (K + 1))))
  obtain ⟨X, hX, hdensity⟩ := H (B ^ K)
  have hXpos : 0 < X := by omega
  let T : ℕ := ⌊(X : ℝ) ^ (1 / (K : ℝ))⌋₊
  have hroot : T ^ K ≤ X ∧ X ≤ (T + 1) ^ K :=
    floor_root_power_bounds X K hXpos (by omega)
  have hBT : B ≤ T := by
    by_contra hnot
    have hpow : (T + 1) ^ K ≤ B ^ K := Nat.pow_le_pow_left (by omega) K
    exact (Nat.not_lt_of_ge (hroot.2.trans hpow)) hX
  have hTbounds : N + 1 ≤ T ∧ 2 ≤ T ∧ 2 ^ K ≤ T ∧ 3 * (K + 1) ≤ T := by
    simpa [B, max_le_iff] using hBT
  have hhi : X ≤ T ^ (K + 1) := by
    calc
      X ≤ (T + 1) ^ K := hroot.2
      _ ≤ (2 * T) ^ K := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ K * T ^ K := by rw [mul_pow]
      _ ≤ T * T ^ K := Nat.mul_le_mul_right _ hTbounds.2.2.1
      _ = T ^ (K + 1) := by rw [pow_succ]; ac_rfl
  have htheta : 0 ≤ ((K : ℝ) - 6) / (K : ℝ) := by
    have hKr : (6 : ℝ) ≤ K := by exact_mod_cast (show 6 ≤ K by omega)
    positivity
  rw [shiftedSmoothCount_nat_rpow X (((K : ℝ) - 6) / (K : ℝ))
    (by omega) htheta] at hdensity
  have hcutoff : ⌊(X : ℝ) ^ (((K : ℝ) - 6) / (K : ℝ))⌋₊ ≤ T ^ (K - 5) :=
    Nat.floor_le_of_le (fixed_real_cutoff_le X T K hK (by omega) hhi)
  have hcard : ((smoothShiftedPrimes X
      ⌊(X : ℝ) ^ (((K : ℝ) - 6) / (K : ℝ))⌋₊).card : ℝ) ≤
      (smoothShiftedPrimes X (T ^ (K - 5))).card := by
    exact_mod_cast Finset.card_le_card (smoothShiftedPrimes_mono X _ _ hcutoff)
  have hp : T ^ (K - 1) < (smoothShiftedPrimes X (T ^ (K - 5))).card := by
    have hr := root_density_lower X T K (by omega) hroot.1
    exact_mod_cast hr.trans_lt (hdensity.trans_le hcard)
  obtain ⟨n, hnN, hn⟩ := fixed_power_of_finite_pool N X T K (by omega)
    hTbounds.2.1 hTbounds.2.2.2 (by omega) hroot.1 hhi hp
  exact ⟨n, hn, hnN⟩

/-- Existential version of the fixed-power implication. -/
theorem exists_positive_power_of_fixed_density
    (H : ∃ K : ℕ, 7 ≤ K ∧ FixedSmoothDensity K) :
    ∃ c : ℝ, 0 < c ∧
      {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  obtain ⟨K, hK, hD⟩ := H
  refine ⟨1 / ((K : ℝ) + 1), by positivity, ?_⟩
  exact infinite_g_fixed_power_of_density K hK hD

#print axioms Erdos821.FixedPower.fixed_numerical_pigeonhole_criterion
#print axioms Erdos821.FixedPower.fixed_threshold_dominates
#print axioms Erdos821.FixedPower.fixed_power_of_finite_pool
#print axioms Erdos821.FixedPower.fixed_real_cutoff_le
#print axioms Erdos821.FixedPower.infinite_g_fixed_power_of_density
#print axioms Erdos821.FixedPower.exists_positive_power_of_fixed_density

end Erdos821.FixedPower

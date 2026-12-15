import Submission.Equivalent
import Submission.Spec

/-!
# Quantitative fixed-smoothness pigeonhole for inverse totients

We keep the smoothness exponent fixed, rather than sending it to zero.  On a
scale `T^K ≤ X ≤ T^(K+1)`, the cutoff is `T^s` and we take
`k = T^(s+1)` primes.  The output capacity costs only one power of `T` per
selected prime, while the binomial coefficient contributes
`T^((K-s-3)*k)`.  By taking `K` large, the additive losses in the exponents
are negligible.  The resulting density criterion is conditional; the input
will be supplied unconditionally at one explicit smoothness exponent in a
separate file.
-/

namespace Erdos821.QuantitativePigeonhole

open Finset
open Erdos821Necessary Erdos821.Pigeonhole Erdos821Equivalent

/-- Near-linear counts at arbitrarily large natural scales for one fixed
smoothness exponent. -/
def FixedThetaSmoothDensity (theta : ℝ) : Prop :=
  ∀ eta : ℝ, 0 < eta → ∀ N : ℕ, ∃ X : ℕ, N < X ∧
    (X : ℝ) ^ (1 - eta) <
      (shiftedSmoothCount X ((X : ℝ) ^ theta) : ℝ)

/-- A finite numerical pigeonhole with a variable smoothness exponent.
The discrete exponent loss is `s+4`, not a fixed fraction of `K`. -/
theorem quantitative_numerical_pigeonhole_criterion (X T K s : ℕ) (P : Finset ℕ)
    (hK : s + 5 ≤ K) (hT : 2 ≤ T) (hTlarge : 3 * (K + 1) ≤ T)
    (hlo : T ^ K ≤ X) (hhi : X ≤ T ^ (K + 1))
    (hpool : T ^ (K - 1) ≤ P.card) :
    smoothCapacity (T ^ s) ((X - 1) / 2) (T ^ (s + 1)) *
        T ^ ((K - (s + 4)) * T ^ (s + 1)) <
      2 * P.card.choose (T ^ (s + 1)) := by
  let Y : ℕ := T ^ s
  let k : ℕ := T ^ (s + 1)
  have hkey : k = T * Y := by
    dsimp [k, Y]
    rw [pow_succ]
    exact Nat.mul_comm _ _
  have hkX : k ≤ X := by
    calc
      k ≤ T ^ K := by
        dsimp [k]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ X := hlo
  have hTle : T ≤ k := by
    dsimp [k]
    exact Nat.le_self_pow (by omega) T
  have hX : 2 ≤ X := by omega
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
  have hshift : k * T ^ (K - (s + 3)) ≤ P.card + 1 - k := by
    have heq : k * T ^ (K - (s + 3)) = T ^ (K - 2) := by
      dsimp [k]
      rw [← pow_add]
      congr 1
      omega
    rw [heq]
    omega
  have hkpos : 0 < k := by dsimp [k]; positivity
  have hchoose : T ^ ((K - (s + 3)) * k) ≤ P.card.choose k := by
    have h := pow_le_choose_of_mul_le hkpos hshift
    rw [← pow_mul] at h
    exact h
  have hchoosepos : 0 < P.card.choose k :=
    (pow_pos (by omega : 0 < T) _).trans_le hchoose
  have hbound : smoothCapacity Y ((X - 1) / 2) k *
      T ^ ((K - (s + 4)) * k) ≤ P.card.choose k := by
    calc
      smoothCapacity Y ((X - 1) / 2) k * T ^ ((K - (s + 4)) * k) ≤
          T ^ k * T ^ ((K - (s + 4)) * k) := Nat.mul_le_mul_right _ hcap
      _ = T ^ ((K - (s + 3)) * k) := by
        rw [← pow_add]
        congr 1
        have heq : K - (s + 3) = 1 + (K - (s + 4)) := by omega
        rw [heq, Nat.add_mul, one_mul]
      _ ≤ P.card.choose k := hchoose
  dsimp [Y, k] at *
  omega

/-- A natural power threshold dominates `((X-1)^k)^c` when its exponent
has the stated budget. -/
theorem quantitative_threshold_dominates (X T K k b : ℕ) (c : ℝ)
    (hT : 1 ≤ T) (hc : 0 ≤ c) (hhi : X ≤ T ^ (K + 1))
    (hbudget : ((K : ℝ) + 1) * c ≤ b) :
    (((X - 1) ^ k : ℕ) : ℝ) ^ c ≤ ((T ^ (b * k) : ℕ) : ℝ) := by
  have hn : (X - 1) ^ k ≤ T ^ ((K + 1) * k) := by
    calc
      (X - 1) ^ k ≤ X ^ k := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      _ ≤ (T ^ (K + 1)) ^ k := Nat.pow_le_pow_left hhi _
      _ = T ^ ((K + 1) * k) := (pow_mul T (K + 1) k).symm
  have hr : (((X - 1) ^ k : ℕ) : ℝ) ≤ (T : ℝ) ^ ((K + 1) * k) := by
    exact_mod_cast hn
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hexp : (((K + 1) * k : ℕ) : ℝ) * c ≤ ((b * k : ℕ) : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hbudget (show (0 : ℝ) ≤ k by positivity)
    push_cast
    nlinarith [hm]
  calc
    (((X - 1) ^ k : ℕ) : ℝ) ^ c ≤ ((T : ℝ) ^ ((K + 1) * k)) ^ c :=
      Real.rpow_le_rpow (by positivity) hr hc
    _ = (T : ℝ) ^ ((((K + 1) * k : ℕ) : ℝ) * c) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ T)]
    _ ≤ (T : ℝ) ^ (((b * k : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hTr hexp
    _ = ((T ^ (b * k) : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]

/-- The real cutoff `X^theta` is covered by the integer cutoff `T^s`. -/
theorem quantitative_real_cutoff_le (X T K s : ℕ) (theta : ℝ)
    (hT : 1 ≤ T) (htheta : 0 ≤ theta) (hhi : X ≤ T ^ (K + 1))
    (hbudget : ((K : ℝ) + 1) * theta ≤ s) :
    (X : ℝ) ^ theta ≤ ((T ^ s : ℕ) : ℝ) := by
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hxr : (X : ℝ) ≤ (T : ℝ) ^ (K + 1) := by exact_mod_cast hhi
  calc
    (X : ℝ) ^ theta ≤ ((T : ℝ) ^ (K + 1)) ^ theta :=
      Real.rpow_le_rpow (by positivity) hxr htheta
    _ = (T : ℝ) ^ (((K + 1 : ℕ) : ℝ) * theta) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ T)]
    _ ≤ (T : ℝ) ^ (s : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hTr
      simpa using hbudget
    _ = ((T ^ s : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]

/-- A sufficiently large finite pool yields a target greater than any
specified `N`, with a fiber strictly larger than the `c`th power. -/
theorem quantitative_power_of_finite_pool (N X T K s : ℕ) (c : ℝ)
    (hK : s + 5 ≤ K) (hT : 2 ≤ T) (hTlarge : 3 * (K + 1) ≤ T)
    (hTN : N ≤ T) (hlo : T ^ K ≤ X) (hhi : X ≤ T ^ (K + 1))
    (hpool : T ^ (K - 1) < (smoothShiftedPrimes X (T ^ s)).card)
    (hc : 0 ≤ c) (hbudget : ((K : ℝ) + 1) * c ≤ (K - (s + 4) : ℕ)) :
    ∃ n > N, (n : ℝ) ^ c < (Erdos821.g n : ℝ) := by
  classical
  let Y : ℕ := T ^ s
  let k : ℕ := T ^ (s + 1)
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
  have hcrit : smoothCapacity Y ((X - 1) / 2) k * T ^ ((K - (s + 4)) * k) <
      2 * P.card.choose k := by
    simpa [Y, k] using quantitative_numerical_pigeonhole_criterion X T K s P
      hK hT hTlarge hlo hhi hpcount
  obtain ⟨n, _, _, _, hnlo, hnhi, hf⟩ :=
    smooth_prime_product_pigeonhole P X Y k (T ^ ((K - (s + 4)) * k)) hP hsmooth hcrit
  have hkT : T ≤ k := by
    dsimp [k]
    exact Nat.le_self_pow (by omega) T
  have hnN : N < n := by
    have hn : N < 2 ^ k := (hTN.trans hkT).trans_lt Nat.lt_two_pow_self
    exact hn.trans_le hnlo
  have hthr := quantitative_threshold_dominates X T K k (K - (s + 4)) c
    (by omega) hc hhi hbudget
  have hpow : (n : ℝ) ^ c ≤ (((X - 1) ^ k : ℕ) : ℝ) ^ c := by
    apply Real.rpow_le_rpow (by positivity) _ hc
    exact_mod_cast hnhi
  have hf' : ((T ^ ((K - (s + 4)) * k) : ℕ) : ℝ) < (Erdos821.g n : ℝ) := by
    change T ^ ((K - (s + 4)) * k) < Erdos821.g n at hf
    exact_mod_cast hf
  exact ⟨n, hnN, (hpow.trans hthr).trans_lt hf'⟩

/-- Discrete exponent budgets with an arbitrarily small relative rounding
loss.  Here `s/K` approximates `theta` from above. -/
theorem exists_quantitative_exponent_parameters (theta c : ℝ)
    (htheta : 0 ≤ theta) (hc : 0 ≤ c) (hgap : theta + c < 1) :
    ∃ K s : ℕ, s + 5 ≤ K ∧ 0 < K ∧
      ((K : ℝ) + 1) * theta ≤ s ∧
      ((K : ℝ) + 1) * c ≤ (K - (s + 4) : ℕ) := by
  have hdelta : 0 < 1 - theta - c := by linarith
  obtain ⟨K, hKbig⟩ := exists_nat_gt ((5 + theta + c) / (1 - theta - c))
  have hKraw : (theta + c) * ((K : ℝ) + 1) + 5 < K := by
    have h := (div_lt_iff₀ hdelta).mp hKbig
    nlinarith
  let s : ℕ := ⌊((K : ℝ) + 1) * theta⌋₊ + 1
  have hf : (⌊((K : ℝ) + 1) * theta⌋₊ : ℝ) ≤ ((K : ℝ) + 1) * theta :=
    Nat.floor_le (by positivity)
  have hslow : ((K : ℝ) + 1) * theta < (s : ℝ) := by
    dsimp [s]
    simpa using Nat.lt_floor_add_one (((K : ℝ) + 1) * theta)
  have hsupper : (s : ℝ) ≤ ((K : ℝ) + 1) * theta + 1 := by
    dsimp [s]
    push_cast
    linarith
  have hcp : 0 ≤ ((K : ℝ) + 1) * c := by positivity
  have hsK : s + 5 ≤ K := by
    have hr : ((s + 4 : ℕ) : ℝ) < K := by
      push_cast
      nlinarith [hKraw, hsupper, hcp]
    have hn : s + 4 < K := by exact_mod_cast hr
    omega
  have hcastsub : ((K - (s + 4) : ℕ) : ℝ) = (K : ℝ) - s - 4 := by
    rw [Nat.cast_sub (show s + 4 ≤ K by omega)]
    push_cast
    ring
  refine ⟨K, s, hsK, by omega, hslow.le, ?_⟩
  rw [hcastsub]
  nlinarith [hKraw, hsupper]

/-- Fixed-smoothness near-linear counts yield every *nonnegative* exponent
strictly below `1-theta`. -/
theorem infinitely_many_g_gt_power_of_density_nonneg (theta c : ℝ)
    (htheta : 0 < theta) (hc : 0 ≤ c) (hgap : c < 1 - theta)
    (H : FixedThetaSmoothDensity theta) :
    {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  have hsum : theta + c < 1 := by linarith
  obtain ⟨K, s, hK, hKpos, hcut, hbudget⟩ :=
    exists_quantitative_exponent_parameters theta c htheta.le hc hsum
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  apply Set.infinite_of_forall_exists_gt
  intro N
  let B : ℕ := max (N + 1) (max 2 (max (2 ^ K) (3 * (K + 1))))
  obtain ⟨X, hX, hdensity⟩ := H (1 / (K : ℝ)) (by positivity) (B ^ K)
  have hXpos : 0 < X := by omega
  let T : ℕ := ⌊(X : ℝ) ^ (1 / (K : ℝ))⌋₊
  have hroot : T ^ K ≤ X ∧ X ≤ (T + 1) ^ K :=
    floor_root_power_bounds X K hXpos hKpos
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
  rw [shiftedSmoothCount_nat_rpow X theta (by omega) htheta.le] at hdensity
  have hcutoff : ⌊(X : ℝ) ^ theta⌋₊ ≤ T ^ s :=
    Nat.floor_le_of_le (quantitative_real_cutoff_le X T K s theta
      (by omega) htheta.le hhi hcut)
  have hcard : ((smoothShiftedPrimes X ⌊(X : ℝ) ^ theta⌋₊).card : ℝ) ≤
      (smoothShiftedPrimes X (T ^ s)).card := by
    exact_mod_cast Finset.card_le_card (smoothShiftedPrimes_mono X _ _ hcutoff)
  have hpool : T ^ (K - 1) < (smoothShiftedPrimes X (T ^ s)).card := by
    have hr := root_density_lower X T K (by omega) hroot.1
    exact_mod_cast hr.trans_lt (hdensity.trans_le hcard)
  obtain ⟨n, hnN, hn⟩ := quantitative_power_of_finite_pool N X T K s c
    hK hTbounds.2.1 hTbounds.2.2.2 (by omega) hroot.1 hhi hpool hc hbudget
  exact ⟨n, hn, hnN⟩

/-- Sharp fixed-smoothness bridge.  If `X^theta`-smooth predecessors occur
with near-linear cardinality at arbitrarily large scales, then every exponent
`c < 1-theta` is beaten by infinitely many inverse-totient fibers.  This
includes nonpositive `c`; there is no claim at the endpoint. -/
theorem infinitely_many_g_gt_power_of_fixed_smooth_density (theta c : ℝ)
    (htheta : 0 < theta) (htheta_one : theta < 1) (hc : c < 1 - theta)
    (H : FixedThetaSmoothDensity theta) :
    {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  let d : ℝ := max c 0
  have hd : 0 ≤ d := le_max_right _ _
  have hgap : d < 1 - theta := max_lt hc (by linarith)
  have hinf := infinitely_many_g_gt_power_of_density_nonneg theta d htheta hd hgap H
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hnN⟩ := hinf.exists_gt (max N 1)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpow : (n : ℝ) ^ c ≤ (n : ℝ) ^ d :=
    Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _)
  exact ⟨n, hpow.trans_lt hn, by omega⟩

/-- At positive natural scales the density count is exactly the number of
primes whose predecessor has every prime factor at most `X^theta`. -/
theorem shiftedSmoothCount_eq_primeFactors (X : ℕ) (theta : ℝ)
    (hX : 1 ≤ X) (htheta : 0 ≤ theta) :
    shiftedSmoothCount X ((X : ℝ) ^ theta) =
      {p : ℕ | p.Prime ∧ p ≤ X ∧
        ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ (X : ℝ) ^ theta}.ncard := by
  rw [shiftedSmoothCount_nat_rpow X theta hX htheta]
  have hpow : 0 ≤ (X : ℝ) ^ theta := Real.rpow_nonneg (by positivity) _
  have hset : (↑(smoothShiftedPrimes X ⌊(X : ℝ) ^ theta⌋₊) : Set ℕ) =
      {p : ℕ | p.Prime ∧ p ≤ X ∧
        ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ (X : ℝ) ^ theta} := by
    ext p
    simp only [Finset.mem_coe, smoothShiftedPrimes, Finset.mem_filter,
      Finset.mem_range, Nat.lt_succ_iff, Set.mem_ofPred_eq]
    simp only [Nat.le_floor_iff hpow]
    tauto
  rw [← hset, Set.ncard_coe_finset]

/-- The sharp bridge with the entire density assumption displayed directly:
`p ≤ X` is prime and every prime factor of `p-1` is at most `X^theta`. -/
theorem infinitely_many_g_gt_power_of_explicit_smooth_density (theta c : ℝ)
    (htheta : 0 < theta) (htheta_one : theta < 1) (hc : c < 1 - theta)
    (H : ∀ eta : ℝ, 0 < eta → ∀ N : ℕ, ∃ X : ℕ, N < X ∧
      (X : ℝ) ^ (1 - eta) <
        ({p : ℕ | p.Prime ∧ p ≤ X ∧
          ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ (X : ℝ) ^ theta}.ncard : ℝ)) :
    {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  apply infinitely_many_g_gt_power_of_fixed_smooth_density theta c htheta htheta_one hc
  intro eta heta N
  obtain ⟨X, hX, hcount⟩ := H eta heta (max N 1)
  refine ⟨X, by omega, ?_⟩
  rw [shiftedSmoothCount_eq_primeFactors X theta (by omega) htheta.le]
  exact hcount

#print axioms quantitative_numerical_pigeonhole_criterion
#print axioms quantitative_power_of_finite_pool
#print axioms exists_quantitative_exponent_parameters
#print axioms infinitely_many_g_gt_power_of_fixed_smooth_density
#print axioms shiftedSmoothCount_eq_primeFactors
#print axioms infinitely_many_g_gt_power_of_explicit_smooth_density

end Erdos821.QuantitativePigeonhole

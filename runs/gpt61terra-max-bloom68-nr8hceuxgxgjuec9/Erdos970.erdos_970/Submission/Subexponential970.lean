import Submission.Kanold970
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# An elementary subexponential Jacobsthal bound

The proof is independent of the two sorry-backed target declarations in `Spec`.
Its prime-counting input is the elementary central-binomial argument: the
product of the primes in `(x, 2x]` divides `choose (2x) x`, which is at most
`4^x`.  Combined with `partial_sieve_cover`, dyadic reciprocal estimates
lead to a subexponential bound for the uniform Jacobsthal function.
-/

open Finset
open scoped BigOperators
open Erdos970 Erdos970Audit Erdos970Kanold

namespace Erdos970Subexp

/-- A dyadic interval has at most `2*2^j/j` primes, in the convenient
cross-multiplied form.  This is an elementary Chebyshev-type estimate. -/
theorem dyadic_prime_card (S : Finset ℕ) (j : ℕ)
    (hprime : ∀ p ∈ S, p.Prime)
    (hlo : ∀ p ∈ S, 2 ^ j < p)
    (hhi : ∀ p ∈ S, p ≤ 2 ^ (j + 1)) :
    j * S.card ≤ 2 * 2 ^ j := by
  let x : ℕ := 2 ^ j
  have hchoosepos : 0 < (x + x).choose x :=
    Nat.choose_pos (Nat.le_add_right x x)
  have hdiv : (∏ p ∈ S, p) ∣ (x + x).choose x := by
    apply Finset.prod_primes_dvd _ (fun p hp ↦ (hprime p hp).prime)
    intro p hp
    apply (hprime p hp).dvd_choose_add (hlo p hp) (hlo p hp)
    have hh := hhi p hp
    simpa [x, pow_succ, mul_two] using hh
  have hprod : (∏ p ∈ S, p) ≤ (x + x).choose x :=
    Nat.le_of_dvd hchoosepos hdiv
  have hlower : x ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) (fun p hp ↦ (hlo p hp).le)
  have hpower : 2 ^ (j * S.card) ≤ 2 ^ (2 * 2 ^ j) := by
    calc
      2 ^ (j * S.card) = x ^ S.card := by simp [x, pow_mul]
      _ ≤ ∏ p ∈ S, p := hlower
      _ ≤ (x + x).choose x := hprod
      _ ≤ 2 ^ (x + x) := Nat.choose_le_two_pow _ _
      _ = 2 ^ (2 * 2 ^ j) := by simp [x, two_mul]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpower

/-- The reciprocal mass in one dyadic prime interval is at most `2/j`,
again expressed without division by `j`. -/
theorem dyadic_prime_reciprocal (S : Finset ℕ) (j : ℕ)
    (hprime : ∀ p ∈ S, p.Prime)
    (hlo : ∀ p ∈ S, 2 ^ j < p)
    (hhi : ∀ p ∈ S, p ≤ 2 ^ (j + 1)) :
    (j : ℚ) * (∑ p ∈ S, (p : ℚ)⁻¹) ≤ 2 := by
  have hxpos : (0 : ℚ) < ((2 ^ j : ℕ) : ℚ) := by positivity
  have hpoint (p : ℕ) (hp : p ∈ S) :
      (p : ℚ)⁻¹ ≤ (((2 ^ j : ℕ) : ℚ))⁻¹ := by
    have hp0 : (0 : ℚ) < p := by exact_mod_cast (hprime p hp).pos
    have hpge : (((2 ^ j : ℕ) : ℚ)) ≤ p := by exact_mod_cast (hlo p hp).le
    exact (inv_le_inv₀ hp0 hxpos).mpr hpge
  have hsum := Finset.sum_le_card_nsmul S (fun p : ℕ ↦ (p : ℚ)⁻¹)
    (((2 ^ j : ℕ) : ℚ)⁻¹) hpoint
  simp only [nsmul_eq_mul, ← div_eq_mul_inv] at hsum
  have hcard : (j : ℚ) * S.card ≤ 2 * ((2 ^ j : ℕ) : ℚ) := by
    exact_mod_cast (dyadic_prime_card S j hprime hlo hhi)
  have hratio : ((j : ℚ) * S.card) / ((2 ^ j : ℕ) : ℚ) ≤ 2 :=
    (div_le_iff₀ hxpos).mpr hcard
  calc
    (j : ℚ) * (∑ p ∈ S, (p : ℚ)⁻¹) ≤
        (j : ℚ) * ((S.card : ℚ) / ((2 ^ j : ℕ) : ℚ)) :=
      mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = ((j : ℚ) * S.card) / ((2 ^ j : ℕ) : ℚ) := by ring
    _ ≤ 2 := hratio

/-- The dyadic bin of a prime: `2^level < p ≤ 2^(level+1)`. -/
def primeLevel (p : ℕ) : ℕ := Nat.log 2 (p - 1)

lemma primeLevel_bounds {p : ℕ} (hp : p.Prime) :
    2 ^ primeLevel p < p ∧ p ≤ 2 ^ (primeLevel p + 1) := by
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hl := Nat.pow_log_le_self 2 hp1
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p - 1)
  dsimp [primeLevel]
  omega

lemma primeLevel_lower {p m : ℕ} (_hp : p.Prime) (h : 2 ^ m < p) :
    m ≤ primeLevel p := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  omega

/-- Reciprocal mass of the primes in one dyadic bin. -/
def levelMass (R : Finset ℕ) (j : ℕ) : ℚ :=
  ∑ p ∈ R.filter (fun p ↦ primeLevel p = j), (p : ℚ)⁻¹

lemma levelMass_nonneg (R : Finset ℕ) (j : ℕ) : 0 ≤ levelMass R j := by
  apply Finset.sum_nonneg
  intro p hp
  positivity

lemma levelMass_mul_le_two (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) (j : ℕ) :
    (j : ℚ) * levelMass R j ≤ 2 := by
  apply dyadic_prime_reciprocal
  · intro p hp
    exact hR p (Finset.mem_filter.mp hp).1
  · intro p hp
    have hlevel := (Finset.mem_filter.mp hp).2
    have hb := (primeLevel_bounds (hR p (Finset.mem_filter.mp hp).1)).1
    simpa [hlevel] using hb
  · intro p hp
    have hlevel := (Finset.mem_filter.mp hp).2
    have hb := (primeLevel_bounds (hR p (Finset.mem_filter.mp hp).1)).2
    simpa [hlevel] using hb

/-- Uniform bound over an interval of dyadic indices. -/
theorem levelMass_interval (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) (m N : ℕ) :
    (m : ℚ) * (∑ j ∈ Ico m N, levelMass R j) ≤ 2 * ((N - m : ℕ) : ℚ) := by
  have hpoint (j : ℕ) (hj : j ∈ Ico m N) :
      (m : ℚ) * levelMass R j ≤ 2 := by
    have hle : (m : ℚ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    exact (mul_le_mul_of_nonneg_right hle (levelMass_nonneg R j)).trans
      (levelMass_mul_le_two R hR j)
  have hsum := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum] at hsum
  simpa only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, mul_comm] using hsum

/-- Separate the bounded dyadic levels from the primes above `2^N`. -/
theorem tail_mass_split (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime)
    (m N k : ℕ) (hcard : R.card ≤ k)
    (hlo : ∀ p ∈ R, 2 ^ m < p) :
    (∑ p ∈ R, (p : ℚ)⁻¹) ≤
      (∑ j ∈ Ico m N, levelMass R j) + (k : ℚ) / ((2 ^ N : ℕ) : ℚ) := by
  classical
  have hlevel (p : ℕ) (hp : p ∈ R) : m ≤ primeLevel p :=
    primeLevel_lower (hR p hp) (hlo p hp)
  have hfilters :
      R.filter (fun p ↦ primeLevel p ∈ Ico m N) =
        R.filter (fun p ↦ primeLevel p < N) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · intro hp
      exact ⟨hp.1, hp.2.2⟩
    · intro hp
      exact ⟨hp.1, hlevel p hp.1, hp.2⟩
  have hfiber : (∑ j ∈ Ico m N, levelMass R j) =
      ∑ p ∈ R.filter (fun p ↦ primeLevel p < N), (p : ℚ)⁻¹ := by
    have hf := Finset.sum_fiberwise_eq_sum_filter R (Ico m N) primeLevel
      (fun p : ℕ ↦ (p : ℚ)⁻¹)
    simpa only [levelMass, hfilters] using hf
  let T := R.filter (fun p ↦ ¬ primeLevel p < N)
  have hTcard : T.card ≤ k := (Finset.card_filter_le R _).trans hcard
  have hpoint (p : ℕ) (hp : p ∈ T) :
      (p : ℚ)⁻¹ ≤ (((2 ^ N : ℕ) : ℚ))⁻¹ := by
    have hpR : p ∈ R := (Finset.mem_filter.mp hp).1
    have hN : N ≤ primeLevel p := by
      have hh := (Finset.mem_filter.mp hp).2
      omega
    have hpN : 2 ^ N ≤ p := by
      have hpow : 2 ^ N ≤ 2 ^ primeLevel p := Nat.pow_le_pow_right (by decide) hN
      exact hpow.trans (primeLevel_bounds (hR p hpR)).1.le
    have hpQ : (0 : ℚ) < p := by exact_mod_cast (hR p hpR).pos
    have hxQ : (0 : ℚ) < ((2 ^ N : ℕ) : ℚ) := by positivity
    have hpNQ : ((2 ^ N : ℕ) : ℚ) ≤ p := by exact_mod_cast hpN
    exact (inv_le_inv₀ hpQ hxQ).mpr hpNQ
  have hTsum := Finset.sum_le_card_nsmul T (fun p : ℕ ↦ (p : ℚ)⁻¹)
    (((2 ^ N : ℕ) : ℚ)⁻¹) hpoint
  simp only [nsmul_eq_mul] at hTsum
  have hcardQ : (T.card : ℚ) ≤ k := by exact_mod_cast hTcard
  have hTupper : (∑ p ∈ T, (p : ℚ)⁻¹) ≤ (k : ℚ) / ((2 ^ N : ℕ) : ℚ) := by
    calc
      _ ≤ (T.card : ℚ) * (((2 ^ N : ℕ) : ℚ)⁻¹) := hTsum
      _ ≤ (k : ℚ) * (((2 ^ N : ℕ) : ℚ)⁻¹) :=
        mul_le_mul_of_nonneg_right hcardQ (by positivity)
      _ = _ := (div_eq_mul_inv _ _).symm
  have hdecomp := Finset.sum_filter_add_sum_filter_not R
    (fun p ↦ primeLevel p < N) (fun p : ℕ ↦ (p : ℚ)⁻¹)
  rw [← hfiber] at hdecomp
  change (∑ j ∈ Ico m N, levelMass R j) +
    (∑ p ∈ T, (p : ℚ)⁻¹) = _ at hdecomp
  linarith

/-- A dyadic cut-off of order `k^(2/3)`. -/
def cutoffTwoThirds (k : ℕ) : ℕ := 2 ^ ((2 * Nat.log 2 k) / 3)

/-- The tail of any set of at most `k` primes above the cutoff has
reciprocal mass at most `31/32`, once `log₂ k ≥ 1000`. -/
theorem tail_reciprocal_two_thirds (k : ℕ) (hk : 1000 ≤ Nat.log 2 k)
    (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) (hcard : R.card ≤ k)
    (hlo : ∀ p ∈ R, cutoffTwoThirds k < p) :
    (∑ p ∈ R, (p : ℚ)⁻¹) ≤ 31 / 32 := by
  let n := Nat.log 2 k
  let m := 2 * n / 3
  let l := 5 * n / 6
  let N := n + 7
  have hn : 1000 ≤ n := hk
  have hmpos : 0 < m := by dsimp [m]; omega
  have hml : m ≤ l := by dsimp [m, l]; omega
  have hlN : l ≤ N := by dsimp [l, N]; omega
  have hfirstNat : 64 * (l - m) ≤ 17 * m := by dsimp [m, l]; omega
  have hsecondNat : 128 * (N - l) ≤ 27 * l := by dsimp [N, l]; omega
  have hfirstQ : (64 : ℚ) * ((l - m : ℕ) : ℚ) ≤ 17 * (m : ℚ) := by
    exact_mod_cast hfirstNat
  have hsecondQ : (128 : ℚ) * ((N - l : ℕ) : ℚ) ≤ 27 * (l : ℚ) := by
    exact_mod_cast hsecondNat
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hmpos
  have hlQ : (0 : ℚ) < l := by exact_mod_cast (show 0 < l by omega)
  have hfirst := levelMass_interval R hR m l
  have hsecond := levelMass_interval R hR l N
  have hS1 : (∑ j ∈ Ico m l, levelMass R j) ≤ (17 : ℚ) / 32 := by
    apply (mul_le_mul_iff_right₀ hmQ).mp
    nlinarith
  have hS2 : (∑ j ∈ Ico l N, levelMass R j) ≤ (27 : ℚ) / 64 := by
    apply (mul_le_mul_iff_right₀ hlQ).mp
    nlinarith
  have hkpow : k ≤ 2 ^ (n + 1) := by
    simpa [n] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have hpowEq : 2 ^ N = 64 * 2 ^ (n + 1) := by
    dsimp [N]
    rw [show n + 7 = (n + 1) + 6 by omega, pow_add]
    norm_num
    ring
  have h64k : 64 * k ≤ 2 ^ N := by
    rw [hpowEq]
    exact Nat.mul_le_mul_left 64 hkpow
  have h64kQ : (64 : ℚ) * k ≤ ((2 ^ N : ℕ) : ℚ) := by exact_mod_cast h64k
  have hpowpos : (0 : ℚ) < ((2 ^ N : ℕ) : ℚ) := by positivity
  have hbig : (k : ℚ) / ((2 ^ N : ℕ) : ℚ) ≤ 1 / 64 := by
    apply (div_le_iff₀ hpowpos).mpr
    linarith
  have htail := tail_mass_split R hR m N k hcard (by simpa [m, n, cutoffTwoThirds] using hlo)
  have hsplit := Finset.sum_Ico_consecutive (levelMass R) hml hlN
  rw [← hsplit] at htail
  linarith

/-- Sum over a monotone finite subdivision of an integer interval. -/
lemma sum_Ico_subdivision {A : Type*} [AddCommMonoid A] (f : ℕ → A)
    (u : ℕ → ℕ) (hu : Monotone u) (r : ℕ) :
    (∑ i ∈ range r, ∑ j ∈ Ico (u i) (u (i + 1)), f j) =
      ∑ j ∈ Ico (u 0) (u r), f j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    exact Finset.sum_Ico_consecutive f (hu (Nat.zero_le r)) (hu (Nat.le_succ r))

/-- Ten index windows between `5n/8` and `n`. -/
def windowEnd (n i : ℕ) : ℕ := (50 + 3 * i) * n / 80

def windowWeight : ℕ → ℕ
  | 0 => 1201
  | 1 => 1134
  | 2 => 1073
  | 3 => 1018
  | 4 => 969
  | 5 => 925
  | 6 => 884
  | 7 => 847
  | 8 => 812
  | _ => 781

lemma windowEnd_monotone (n : ℕ) : Monotone (windowEnd n) := by
  intro i j hij
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_right n
  omega

lemma windowEnd_zero (n : ℕ) : windowEnd n 0 = 5 * n / 8 := by
  dsimp [windowEnd]
  omega

lemma windowEnd_ten (n : ℕ) : windowEnd n 10 = n := by
  simp [windowEnd]

/-- Exact rational slack for the ten windows, uniformly for large `n`. -/
lemma window_arithmetic (n i : ℕ) (hn : 100000 ≤ n) (hi : i < 10) :
    20000 * (windowEnd n (i + 1) - windowEnd n i) ≤
      windowWeight i * windowEnd n i := by
  interval_cases i <;> norm_num [windowEnd, windowWeight] <;> omega

lemma windowEnd_pos (n i : ℕ) (hn : 100000 ≤ n) : 0 < windowEnd n i := by
  have h0 : 0 < windowEnd n 0 := by rw [windowEnd_zero]; omega
  exact lt_of_lt_of_le h0 (windowEnd_monotone n (Nat.zero_le i))

/-- Sum of reciprocal masses in the ten windows is at most `0.9644`. -/
lemma window_mass_bound (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime)
    (n : ℕ) (hn : 100000 ≤ n) :
    (∑ j ∈ Ico (5 * n / 8) n, levelMass R j) ≤ (9644 : ℚ) / 10000 := by
  have hone (i : ℕ) (hi : i ∈ range 10) :
      (∑ j ∈ Ico (windowEnd n i) (windowEnd n (i + 1)), levelMass R j) ≤
        (windowWeight i : ℚ) / 10000 := by
    have hi' : i < 10 := Finset.mem_range.mp hi
    have hm : (0 : ℚ) < windowEnd n i := by
      exact_mod_cast windowEnd_pos n i hn
    have ha := window_arithmetic n i hn hi'
    have haQ : (20000 : ℚ) * ((windowEnd n (i + 1) - windowEnd n i : ℕ) : ℚ) ≤
        (windowWeight i : ℚ) * (windowEnd n i : ℚ) := by
      exact_mod_cast ha
    have hb := levelMass_interval R hR (windowEnd n i) (windowEnd n (i + 1))
    apply (mul_le_mul_iff_right₀ hm).mp
    nlinarith
  have hsum := Finset.sum_le_sum hone
  have hpartition := sum_Ico_subdivision (levelMass R) (windowEnd n)
    (windowEnd_monotone n) 10
  rw [windowEnd_zero, windowEnd_ten] at hpartition
  rw [hpartition] at hsum
  have hweight : (∑ i ∈ range 10, (windowWeight i : ℚ) / 10000) =
      (9644 : ℚ) / 10000 := by
    norm_num [windowWeight, Finset.sum_range_succ]
  linarith

/-- A dyadic cut-off of order `k^(5/8)`. -/
def cutoffFiveEighths (k : ℕ) : ℕ := 2 ^ ((5 * Nat.log 2 k) / 8)

/-- The elementary binomial prime-counting estimate makes the reciprocal
mass above `k^(5/8)` strictly less than one. -/
theorem tail_reciprocal_five_eighths (k : ℕ) (hk : 100000 ≤ Nat.log 2 k)
    (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) (hcard : R.card ≤ k)
    (hlo : ∀ p ∈ R, cutoffFiveEighths k < p) :
    (∑ p ∈ R, (p : ℚ)⁻¹) ≤ 31 / 32 := by
  let n := Nat.log 2 k
  let m := 5 * n / 8
  let N := n + 10
  have hn : 100000 ≤ n := hk
  have hmn : m ≤ n := by dsimp [m]; omega
  have hnN : n ≤ N := by dsimp [N]; omega
  have hsmall : (∑ j ∈ Ico m n, levelMass R j) ≤ (9644 : ℚ) / 10000 := by
    exact window_mass_bound R hR n hn
  have hnQ : (100000 : ℚ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℚ) < n := by linarith
  have hextra0 := levelMass_interval R hR n N
  have hdiff : N - n = 10 := by dsimp [N]; omega
  rw [hdiff] at hextra0
  norm_num only [Nat.cast_ofNat] at hextra0
  have hextra : (∑ j ∈ Ico n N, levelMass R j) ≤ (1 : ℚ) / 5000 := by
    apply (mul_le_mul_iff_right₀ hnpos).mp
    nlinarith
  have hkpow : k ≤ 2 ^ (n + 1) := by
    simpa [n] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have hpowEq : 2 ^ N = 512 * 2 ^ (n + 1) := by
    dsimp [N]
    rw [show n + 10 = (n + 1) + 9 by omega, pow_add]
    norm_num
    ring
  have h512k : 512 * k ≤ 2 ^ N := by
    rw [hpowEq]
    exact Nat.mul_le_mul_left 512 hkpow
  have h512kQ : (512 : ℚ) * k ≤ ((2 ^ N : ℕ) : ℚ) := by exact_mod_cast h512k
  have hpowpos : (0 : ℚ) < ((2 ^ N : ℕ) : ℚ) := by positivity
  have hbig : (k : ℚ) / ((2 ^ N : ℕ) : ℚ) ≤ 1 / 512 := by
    apply (div_le_iff₀ hpowpos).mpr
    linarith
  have htail := tail_mass_split R hR m N k hcard (by simpa [m, n, cutoffFiveEighths] using hlo)
  have hsplit := Finset.sum_Ico_consecutive (levelMass R) hmn hnN
  rw [← hsplit] at htail
  linarith

/-- The partial-sieve length with a reciprocal-gap multiplier `B`. -/
def sieveLength (B k t : ℕ) : ℕ :=
  B * (k + 1) * (t + 1) * 2 ^ (t / 3 + 2)

/-- A fixed reciprocal-mass gap turns the partial sieve into a uniform
interval bound.  The polynomial factor uses the size of the core, not `k`
a second time. -/
theorem isBound_of_tail (B k t : ℕ)
    (htail : ∀ R : Finset ℕ, (∀ p ∈ R, p.Prime) → R.card ≤ k →
      (∀ p ∈ R, t < p) →
      (1 : ℚ) ≤ (B : ℚ) * (1 - ∑ p ∈ R, (p : ℚ)⁻¹)) :
    IsJacobsthalBound k (sieveLength B k t) := by
  classical
  apply (int_iff_nat_starts k (sieveLength B k t)).mpr
  intro n hn hcard a
  by_contra hno
  let P := n.primeFactors
  let Q := P.filter (fun p ↦ p ≤ t)
  let R := P.filter (fun p ↦ t < p)
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp ↦ hP p (Finset.mem_filter.mp hp).1
  have hR : ∀ p ∈ R, p.Prime := fun p hp ↦ hP p (Finset.mem_filter.mp hp).1
  have hRcard : R.card ≤ k := (Finset.card_filter_le P _).trans hcard
  have hQwheel : Q.card ≤ t / 3 + 2 :=
    small_prime_card Q t hQ (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have hQsub : Q ⊆ Icc 1 t := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(hQ p hp).pos, (Finset.mem_filter.mp hp).2⟩
  have hQt : Q.card ≤ t := by
    have hh := Finset.card_le_card hQsub
    simp only [Nat.card_Icc] at hh
    omega
  have hdisj : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro p hp hpr
    have hpq := (Finset.mem_filter.mp hp).2
    have hpr := (Finset.mem_filter.mp hpr).2
    omega
  have cover : ∀ x ∈ Ico a (a + sieveLength B k t),
      (∃ q ∈ Q, q ∣ x) ∨ (∃ p ∈ R, p ∣ x) := by
    intro x hx
    obtain ⟨p, hpP, hpx⟩ := interval_prime_cover n a (sieveLength B k t) hn hno x hx
    by_cases hp : p ≤ t
    · exact Or.inl ⟨p, Finset.mem_filter.mpr ⟨hpP, hp⟩, hpx⟩
    · exact Or.inr ⟨p, Finset.mem_filter.mpr ⟨hpP, by omega⟩, hpx⟩
  have hsieve := partial_sieve_cover Q R hQ hR hdisj a (sieveLength B k t) cover
  have hgap := htail R hR hRcard (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have hden := density_lower Q (fun q hq ↦ (hQ q hq).two_le)
  have hden0 : 0 ≤ density Q := density_nonneg (fun q hq ↦ (hQ q hq).two_le)
  have hden1 : (1 : ℚ) ≤ ((t : ℚ) + 1) * density Q := by
    have hQtQ : (Q.card : ℚ) ≤ t := by exact_mod_cast hQt
    nlinarith [mul_nonneg (sub_nonneg.mpr hQtQ) hden0]
  have hpair : (1 : ℚ) ≤ (((t : ℚ) + 1) * density Q) *
      ((B : ℚ) * (1 - ∑ p ∈ R, (p : ℚ)⁻¹)) :=
    one_le_mul_of_one_le_of_one_le hden1 hgap
  have hpow : (2 : ℚ) ^ Q.card ≤ (2 : ℚ) ^ (t / 3 + 2) :=
    pow_le_pow_right₀ (by norm_num) hQwheel
  have hRcardQ : (R.card : ℚ) ≤ k := by exact_mod_cast hRcard
  have hpairMul := mul_le_mul_of_nonneg_right hpair
    (show (0 : ℚ) ≤ ((k : ℚ) + 1) * (2 : ℚ) ^ (t / 3 + 2) by positivity)
  have hpowMul := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℚ) ≤ (k : ℚ) + 1)
  have hcardMul := mul_le_mul_of_nonneg_right (by linarith :
    (R.card : ℚ) + 1 ≤ (k : ℚ) + 1) (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ Q.card)
  have hLcast : (sieveLength B k t : ℚ) =
      (B : ℚ) * ((k : ℚ) + 1) * ((t : ℚ) + 1) * (2 : ℚ) ^ (t / 3 + 2) := by
    simp only [sieveLength, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one]
  have hLfact : (sieveLength B k t : ℚ) * density Q *
      (1 - ∑ p ∈ R, (p : ℚ)⁻¹) =
      (((t : ℚ) + 1) * density Q) * ((B : ℚ) *
        (1 - ∑ p ∈ R, (p : ℚ)⁻¹)) *
        (((k : ℚ) + 1) * (2 : ℚ) ^ (t / 3 + 2)) := by
    rw [hLcast]
    ring
  rw [hLfact] at hsieve
  nlinarith

/-- An explicit dyadic subexponential interval bound for all large `k`. -/
theorem isBound_two_thirds (k : ℕ) (hk : 1000 ≤ Nat.log 2 k) :
    IsJacobsthalBound k (sieveLength 32 k (cutoffTwoThirds k)) := by
  apply isBound_of_tail
  intro R hR hcard hlo
  have h := tail_reciprocal_two_thirds k hk R hR hcard hlo
  norm_num
  linarith

theorem function_le_two_thirds_dyadic (k : ℕ) (hk : 1000 ≤ Nat.log 2 k) :
    jacobsthalFunction k ≤ sieveLength 32 k (cutoffTwoThirds k) :=
  Nat.sInf_le (isBound_two_thirds k hk)

/-- A length `32 (k+1)(t+1) 2^(t/3+2)` works at the `5/8` cut-off. -/
theorem isBound_five_eighths (k : ℕ) (hk : 100000 ≤ Nat.log 2 k) :
    IsJacobsthalBound k (sieveLength 32 k (cutoffFiveEighths k)) := by
  apply isBound_of_tail
  intro R hR hcard hlo
  have h := tail_reciprocal_five_eighths k hk R hR hcard hlo
  norm_num
  linarith

theorem function_le_five_eighths_dyadic (k : ℕ) (hk : 100000 ≤ Nat.log 2 k) :
    jacobsthalFunction k ≤ sieveLength 32 k (cutoffFiveEighths k) :=
  Nat.sInf_le (isBound_five_eighths k hk)

/-- A dyadic rational-power cutoff is bounded by the corresponding real
power.  This is valid for any nonnegative numerator and positive denominator. -/
lemma dyadic_cutoff_le_rpow (a b k : ℕ) (hb : 0 < b) (hk : 0 < k) :
    ((2 ^ ((a * Nat.log 2 k) / b) : ℕ) : ℝ) ≤ (k : ℝ) ^ ((a : ℝ) / b) := by
  let n := Nat.log 2 k
  let m := a * n / b
  let t := 2 ^ m
  have hindex : m * b ≤ n * a := by
    have h := Nat.div_mul_le_self (a * n) b
    dsimp [m]
    simpa [Nat.mul_comm] using h
  have hlog : 2 ^ n ≤ k := by
    exact Nat.pow_log_le_self 2 (ne_of_gt hk)
  have hpowNat : t ^ b ≤ k ^ a := by
    calc
      t ^ b = 2 ^ (m * b) := by simp [t, pow_mul]
      _ ≤ 2 ^ (n * a) := Nat.pow_le_pow_right (by decide) hindex
      _ = (2 ^ n) ^ a := by rw [pow_mul]
      _ ≤ k ^ a := Nat.pow_le_pow_left hlog a
  have hpowR : (t : ℝ) ^ b ≤ (k : ℝ) ^ a := by exact_mod_cast hpowNat
  have hpow := Real.rpow_le_rpow (show (0 : ℝ) ≤ (t : ℝ) ^ b by positivity) hpowR
    (show (0 : ℝ) ≤ (b : ℝ)⁻¹ by positivity)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg t) b ((b : ℝ)⁻¹),
    ← Real.rpow_natCast_mul (Nat.cast_nonneg k) a ((b : ℝ)⁻¹)] at hpow
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hb)
  simp only [mul_inv_cancel₀ hb0, Real.rpow_one] at hpow
  simpa only [t, m, n, div_eq_mul_inv] using hpow

lemma cutoffFiveEighths_le_ceil (k : ℕ) (hk : 0 < k) :
    cutoffFiveEighths k ≤ ⌈(k : ℝ) ^ ((5 : ℝ) / 8)⌉₊ := by
  have h := dyadic_cutoff_le_rpow 5 8 k (by decide) hk
  exact Nat.cast_le.mp (h.trans (Nat.le_ceil _))

/-- For positive `k`, the core cutoff itself is at most `k`. -/
lemma cutoffFiveEighths_le_self (k : ℕ) (hk : 0 < k) : cutoffFiveEighths k ≤ k := by
  have hidx : (5 * Nat.log 2 k) / 8 ≤ Nat.log 2 k := by omega
  calc
    cutoffFiveEighths k ≤ 2 ^ Nat.log 2 k := Nat.pow_le_pow_right (by decide) hidx
    _ ≤ k := Nat.pow_log_le_self 2 (ne_of_gt hk)

/-- The eventual upper bound with the real-power cutoff, keeping the wheel
improvement in the exponent and the smaller core factor. -/
theorem function_le_five_eighths_eventually (k : ℕ)
    (hk : 100000 ≤ Nat.log 2 k) :
    jacobsthalFunction k ≤
      32 * (k + 1) * (⌈(k : ℝ) ^ ((5 : ℝ) / 8)⌉₊ + 1) *
        2 ^ (⌈(k : ℝ) ^ ((5 : ℝ) / 8)⌉₊ / 3 + 2) := by
  have hkpos : 0 < k := by
    by_contra h
    have : k = 0 := by omega
    subst k
    simp at hk
  have ht := cutoffFiveEighths_le_ceil k hkpos
  have hbound := function_le_five_eighths_dyadic k hk
  calc
    jacobsthalFunction k ≤ sieveLength 32 k (cutoffFiveEighths k) := hbound
    _ ≤ 32 * (k + 1) * (⌈(k : ℝ) ^ ((5 : ℝ) / 8)⌉₊ + 1) *
        2 ^ (⌈(k : ℝ) ^ ((5 : ℝ) / 8)⌉₊ / 3 + 2) := by
      unfold sieveLength
      gcongr
      norm_num

/-- Extend a sufficiently-large sieve estimate to every `k`, using Kanold's
bound for the finite initial segment.  Keeping the threshold abstract also
avoids evaluating the enormous (and immaterial) witness for the constant. -/
lemma uniformize_sieve_bound (D K : ℕ) (s : ℕ → ℕ)
    (hlarge : ∀ k : ℕ, K ≤ k →
      jacobsthalFunction k ≤ D * (k + 1) * (s k + 1) * 2 ^ (s k / 3 + 2)) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤ C * (k + 1) * (s k + 1) * 2 ^ (s k / 3 + 2) := by
  let B : ℕ := 2 ^ K
  let C : ℕ := B + (D + 1)
  have hCB : B ≤ C := Nat.le_add_right B (D + 1)
  have hCsucc : D + 1 ≤ C := Nat.le_add_left (D + 1) B
  have hCD : D ≤ C := (Nat.le_succ D).trans hCsucc
  have hCpos : 0 < C := lt_of_lt_of_le (Nat.zero_lt_succ D) hCsucc
  refine ⟨C, hCpos, ?_⟩
  intro k
  by_cases hklarge : K ≤ k
  · have h := hlarge k hklarge
    calc
      jacobsthalFunction k ≤ D * (k + 1) * (s k + 1) * 2 ^ (s k / 3 + 2) := h
      _ ≤ C * (k + 1) * (s k + 1) * 2 ^ (s k / 3 + 2) := by gcongr
  · have hk : k ≤ K := (Nat.lt_of_not_ge hklarge).le
    have hkpow : 2 ^ k ≤ B := Nat.pow_le_pow_right (by decide) hk
    calc
      jacobsthalFunction k ≤ 2 ^ k := jacobsthalFunction_le_two_pow k
      _ ≤ B := hkpow
      _ ≤ C := hCB
      _ ≤ C * (k + 1) := Nat.le_mul_of_pos_right C (by omega)
      _ ≤ C * (k + 1) * (s k + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ C * (k + 1) * (s k + 1) * 2 ^ (s k / 3 + 2) :=
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

/-- Uniform version, with an absolute constant for the finitely many small
values.  The constant is deliberately not optimized. -/
theorem exists_uniform_five_eighths_core :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤
        C * (k + 1) * (⌈(k : ℝ) ^ ((5 : ℝ) / 8)⌉₊ + 1) *
          2 ^ (⌈(k : ℝ) ^ ((5 : ℝ) / 8)⌉₊ / 3 + 2) := by
  apply uniformize_sieve_bound 32 (2 ^ (100000 : ℕ))
    (fun k ↦ ⌈(k : ℝ) ^ ((5 : ℝ) / 8)⌉₊)
  intro k hk
  apply function_le_five_eighths_eventually
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) hk

lemma ceil_five_eighths_le_self (k : ℕ) :
    ⌈(k : ℝ) ^ ((5 : ℝ) / 8)⌉₊ ≤ k := by
  by_cases hk : k = 0
  · subst k
    simp
  · have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    apply Nat.ceil_le.mpr
    have h := Real.rpow_le_rpow_of_exponent_le hk1 (show (5 : ℝ) / 8 ≤ 1 by norm_num)
    simpa using h

/-- A global `poly(k) * 2^(ceil(k^(5/8))/3 + 2)` bound. -/
theorem exists_uniform_five_eighths :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤
        C * (k + 1) ^ 2 * 2 ^ (⌈(k : ℝ) ^ ((5 : ℝ) / 8)⌉₊ / 3 + 2) := by
  obtain ⟨C, hC, h⟩ := exists_uniform_five_eighths_core
  refine ⟨C, hC, ?_⟩
  intro k
  calc
    jacobsthalFunction k ≤ C * (k + 1) * (⌈(k : ℝ) ^ ((5 : ℝ) / 8)⌉₊ + 1) *
        2 ^ (⌈(k : ℝ) ^ ((5 : ℝ) / 8)⌉₊ / 3 + 2) := h k
    _ ≤ C * (k + 1) * (k + 1) *
        2 ^ (⌈(k : ℝ) ^ ((5 : ℝ) / 8)⌉₊ / 3 + 2) := by
      gcongr
      exact ceil_five_eighths_le_self k
    _ = C * (k + 1) ^ 2 * 2 ^ (⌈(k : ℝ) ^ ((5 : ℝ) / 8)⌉₊ / 3 + 2) := by ring

lemma log_add_one_le_four_power (k : ℕ) (hk : 0 < k) :
    Real.log ((k : ℝ) + 1) ≤ 4 * (k : ℝ) ^ ((5 : ℝ) / 8) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hpow2 : (2 : ℝ) ^ ((5 : ℝ) / 8) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show (5 : ℝ) / 8 ≤ 1 by norm_num)
    simpa using h
  have hkpow0 : 0 ≤ (k : ℝ) ^ ((5 : ℝ) / 8) := by positivity
  have hpow : ((k : ℝ) + 1) ^ ((5 : ℝ) / 8) ≤
      2 * (k : ℝ) ^ ((5 : ℝ) / 8) := by
    calc
      ((k : ℝ) + 1) ^ ((5 : ℝ) / 8) ≤ (2 * (k : ℝ)) ^ ((5 : ℝ) / 8) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ ((5 : ℝ) / 8) * (k : ℝ) ^ ((5 : ℝ) / 8) :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (k : ℝ) ^ ((5 : ℝ) / 8) := mul_le_mul_of_nonneg_right hpow2 hkpow0
  have hlog := Real.log_le_rpow_div (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
    (show (0 : ℝ) < 5 / 8 by norm_num)
  nlinarith

/-- The explicit uniform bound is subexponential: for a fixed positive
constant `A`, `h(k) ≤ exp(A*k^(5/8))` for every positive `k`. -/
theorem exists_exp_five_eighths :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ Real.exp (A * (k : ℝ) ^ ((5 : ℝ) / 8)) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_five_eighths
  refine ⟨(C : ℝ) + 12, by positivity, ?_⟩
  intro k hk
  let X : ℝ := (k : ℝ) ^ ((5 : ℝ) / 8)
  let q : ℕ := ⌈X⌉₊
  let e : ℕ := q / 3 + 2
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hX : (1 : ℝ) ≤ X :=
    Real.one_le_rpow hk1 (by norm_num)
  have hX0 : 0 ≤ X := by linarith
  have hlog := log_add_one_le_four_power k hk
  change Real.log ((k : ℝ) + 1) ≤ 4 * X at hlog
  have hpoly : ((k : ℝ) + 1) ^ 2 ≤ Real.exp (8 * X) := by
    calc
      ((k : ℝ) + 1) ^ 2 = Real.exp (2 * Real.log ((k : ℝ) + 1)) := by
        have hh := Real.exp_nat_mul (Real.log ((k : ℝ) + 1)) 2
        rw [Real.exp_log (show (0 : ℝ) < (k : ℝ) + 1 by positivity)] at hh
        norm_num only [Nat.cast_ofNat] at hh
        exact hh.symm
      _ ≤ Real.exp (8 * X) := Real.exp_le_exp.mpr (by linarith)
  have hq : (q : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hX0).le
  have he : (e : ℝ) ≤ 4 * X := by
    have heNat : e ≤ q + 2 := Nat.add_le_add_right (Nat.div_le_self q 3) 2
    have heReal : (e : ℝ) ≤ (q : ℝ) + 2 := by exact_mod_cast heNat
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hpow : (2 : ℝ) ^ e ≤ Real.exp (4 * X) := by
    calc
      (2 : ℝ) ^ e = Real.exp ((e : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (4 * X) := Real.exp_le_exp.mpr (by
        have hmul := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
        linarith)
  have hCX : (C : ℝ) ≤ (C : ℝ) * X := by nlinarith [(Nat.cast_nonneg C : (0 : ℝ) ≤ (C : ℝ))]
  have hconst : (C : ℝ) ≤ Real.exp ((C : ℝ) * X) := by
    calc
      (C : ℝ) ≤ Real.exp (C : ℝ) := by linarith [Real.add_one_le_exp (C : ℝ)]
      _ ≤ Real.exp ((C : ℝ) * X) := Real.exp_le_exp.mpr hCX
  have hreal : (jacobsthalFunction k : ℝ) ≤
      (C : ℝ) * ((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ e := by
    have hh := hbound k
    change jacobsthalFunction k ≤ C * (k + 1) ^ 2 * 2 ^ e at hh
    exact_mod_cast hh
  calc
    (jacobsthalFunction k : ℝ) ≤
        (C : ℝ) * ((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ e := hreal
    _ ≤ Real.exp ((C : ℝ) * X) * Real.exp (8 * X) * Real.exp (4 * X) := by
      gcongr
    _ = Real.exp (((C : ℝ) + 12) * X) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

#print axioms dyadic_prime_card
#print axioms dyadic_prime_reciprocal
#print axioms levelMass_interval

end Erdos970Subexp

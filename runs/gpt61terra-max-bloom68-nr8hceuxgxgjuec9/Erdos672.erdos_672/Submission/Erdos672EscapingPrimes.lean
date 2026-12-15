import Submission.Erdos672RowBarrier

/-!
# Finite-prime buffering for the Erdős 672 endpoint model

Multiplying the factorial start by an arbitrary positive `l`th power leaves
its small-prime endpoint rows unchanged.  If that multiplier is divisible by
all primes in a prescribed interval above the length, then every such
large-prime valuation is individually divisible by `l`.  Thus any finite
initial set of the large-prime witness conditions can hold simultaneously
for an actual primitive AP, even while the small-row rank is maximal.

These APs are not asserted to have perfect-power product.  The theorem for
squares and cubes at the end shows, in fact, that an obstructing prime can
be forced beyond any prescribed bound.  This does not prove Erdős 672.
-/
set_option maxHeartbeats 0
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open Finset

namespace Erdos672EscapingPrimes
open Erdos672RowBarrier

/-- A positive power buffer does not alter the relevant start's power class. -/
def bufferedStart (k l z : ℕ) : ℕ := factorialStart k l * z^l

theorem buffered_pos (k l z : ℕ) (hz : 0 < z) : 0 < bufferedStart k l z := by
  unfold bufferedStart
  exact mul_pos (factorial_start_pos k l) (pow_pos hz _)

/-- Away from the endpoint the buffered progression has exact index valuations. -/
theorem buffered_distance (k l z i : ℕ) (hk : 0 < k) (hl : 2 ≤ l) (hz : 0 < z)
    (hi : 0 < i) (hik : i < k) (r : Nat.primesBelow k) :
    padicValNat r.val (bufferedStart k l z+i) = padicValNat r.val i := by
  have hr : r.val.Prime := (Nat.mem_primesBelow.mp r.property).2
  have hrk : r.val < k := (Nat.mem_primesBelow.mp r.property).1
  letI : Fact r.val.Prime := ⟨hr⟩
  have hF0 : (k-1).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hiF : i ∣ (k-1).factorial := Nat.dvd_factorial hi (by omega)
  have hile : padicValNat r.val i ≤ padicValNat r.val (k-1).factorial := by
    have h := ((Nat.factorization_le_iff_dvd hi.ne' hF0).mpr hiF) r.val
    simpa [Nat.factorization_def _ hr] using h
  have hrF : r.val ∣ (k-1).factorial := Nat.dvd_factorial hr.pos (by omega)
  have hvpos : 0 < padicValNat r.val (k-1).factorial := by
    have hh : r.val^1 ∣ (k-1).factorial := by simpa using hrF
    have h := (padicValNat_dvd_iff_le hF0).mp hh
    omega
  have hNval : padicValNat r.val (bufferedStart k l z) =
      (2*l-1)*padicValNat r.val (k-1).factorial + l*padicValNat r.val z := by
    rw [bufferedStart,
      padicValNat.mul (factorial_start_pos k l).ne' (pow_ne_zero _ hz.ne'),
      factorialStart, padicValNat.pow, padicValNat.pow]
  have hlt : padicValNat r.val i < padicValNat r.val (bufferedStart k l z) := by
    rw [hNval]
    have hexp : 2 ≤ 2*l-1 := by omega
    have hm := Nat.mul_le_mul_right (padicValNat r.val (k-1).factorial) hexp
    omega
  have hiq : (i:ℚ) ≠ 0 := by exact_mod_cast hi.ne'
  have hNq : (bufferedStart k l z : ℚ) ≠ 0 := by exact_mod_cast (buffered_pos k l z hz).ne'
  have hsumq : (i:ℚ)+(bufferedStart k l z:ℚ) ≠ 0 := by positivity
  have hltq : padicValRat r.val (i:ℚ) < padicValRat r.val (bufferedStart k l z:ℚ) := by
    simpa only [padicValRat.of_nat, Nat.cast_lt] using hlt
  have heq := padicValRat.add_eq_of_lt hsumq hiq hNq hltq
  rw [← Nat.cast_add, padicValRat.of_nat, padicValRat.of_nat] at heq
  have heq' : padicValNat r.val (i+bufferedStart k l z) = padicValNat r.val i := by
    exact_mod_cast heq
  simpa [Nat.add_comm] using heq'

/-- The complete small-prime profile is unchanged by a power buffer. -/
theorem buffered_matches (k l z i : ℕ) (hk : 0 < k) (hl : 2 ≤ l) (hz : 0 < z)
    (hi : i < k) (r : Nat.primesBelow k) :
    (padicValNat r.val (bufferedStart k l z+i) : ZMod l) = endpointColumn k l i r := by
  have hr : r.val.Prime := (Nat.mem_primesBelow.mp r.property).2
  letI : Fact r.val.Prime := ⟨hr⟩
  by_cases hi0 : i = 0
  · subst i
    have hb := factorial_start_matches k l 0 hk hl (by omega) r
    simp only [Nat.add_zero] at hb ⊢
    rw [bufferedStart,
      padicValNat.mul (factorial_start_pos k l).ne' (pow_ne_zero _ hz.ne'),
      padicValNat.pow, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    exact hb
  · have hpos : 0 < i := Nat.pos_of_ne_zero hi0
    rw [buffered_distance k l z i hk hl hz hpos hi r]
    simp [endpointColumn, Erdos672PrimeRows.distanceRow, hi0, Nat.dist_zero_right]

/-- All small-prime rows of a buffered AP are balanced. -/
theorem buffered_balanced (k l z : ℕ) (hk : 0 < k) (hl : 2 ≤ l) (hz : 0 < z)
    (r : Nat.primesBelow k) :
    ∑ i ∈ Finset.range k, (padicValNat r.val (bufferedStart k l z+i) : ZMod l) = 0 := by
  calc
    _ = ∑ i ∈ Finset.range k, endpointColumn k l i r := by
      apply Finset.sum_congr rfl
      intro i hi
      exact buffered_matches k l z i hk hl hz (Finset.mem_range.mp hi) r
    _ = 0 := endpoint_balanced k l hk r

/-- Buffering preserves the maximum possible small-prime rank. -/
theorem buffered_rank (k l z : ℕ) [Fact l.Prime] (hk : 0 < k) (hz : 0 < z) :
    Erdos672RankZeroSum.apValueRank k (bufferedStart k l z) 1 l =
      (Nat.primesBelow k).card := by
  classical
  have hl : 2 ≤ l := (Fact.out : l.Prime).two_le
  have himage : (fun i : ℕ => fun r : Nat.primesBelow k =>
      (padicValNat r.val (bufferedStart k l z+i*1) : ZMod l)) '' (Finset.range k : Set ℕ) =
      endpointColumn k l '' (Finset.range k : Set ℕ) := by
    apply Set.image_congr
    intro i hi
    funext r
    simpa using buffered_matches k l z i hk hl hz (Finset.mem_range.mp hi) r
  unfold Erdos672RankZeroSum.apValueRank Erdos672RankZeroSum.valueRank
  rw [himage]
  change Erdos672RankZeroSum.valueRank l (Finset.range k) (endpointColumn k l) = _
  exact endpoint_full_rank k l

/-- The power buffer also preserves every short progression's row sums. -/
theorem buffered_selected_row_sums_iff (k l z a h m : ℕ) (hk : 0 < k)
    (hl : 2 ≤ l) (hz : 0 < z) (hm : 0 < m) (hend : a+(m-1)*h < k) :
    (∀ r : Nat.primesBelow k,
      ∑ j ∈ Finset.range m, (padicValNat r.val (bufferedStart k l z+(a+j*h)) : ZMod l) = 0) ↔
    (∀ r : Nat.primesBelow k,
      ∑ j ∈ Finset.range m, endpointColumn k l (a+j*h) r = 0) := by
  have heq (r : Nat.primesBelow k) :
      (∑ j ∈ Finset.range m, (padicValNat r.val (bufferedStart k l z+(a+j*h)) : ZMod l)) =
      ∑ j ∈ Finset.range m, endpointColumn k l (a+j*h) r := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ m-1 := by have := Finset.mem_range.mp hj; omega
    have hmulle := Nat.mul_le_mul_right h hjle
    have hjk : a+j*h < k := by omega
    exact buffered_matches k l z (a+j*h) hk hl hz hjk r
  constructor <;> intro hs r
  · rw [← heq r]
    exact hs r
  · rw [heq r]
    exact hs r

/-- Every buffered square example avoids the required four-index zero-sum AP. -/
theorem buffered_square_no_four_AP (k z a h : ℕ) (hk : 7 ≤ k) (hz : 0 < z)
    (hh : 0 < h) (hend : a+3*h < k) :
    ¬ (∀ r : Nat.primesBelow k,
      ∑ j ∈ Finset.range 4, (padicValNat r.val (bufferedStart k 2 z+(a+j*h)) : ZMod 2) = 0) := by
  intro hsum
  apply endpoint_square_no_four_AP k a h hk hh hend
  exact (buffered_selected_row_sums_iff k 2 z a h 4 (by omega) (by omega) hz
    (by omega) (by simpa using hend)).mp hsum

/-- Every buffered cubic example avoids the required three-index zero-sum AP. -/
theorem buffered_cubic_no_three_AP (k z a h : ℕ) (hk : 5 ≤ k) (hz : 0 < z)
    (hh : 0 < h) (hend : a+2*h < k) :
    ¬ (∀ r : Nat.primesBelow k,
      ∑ j ∈ Finset.range 3, (padicValNat r.val (bufferedStart k 3 z+(a+j*h)) : ZMod 3) = 0) := by
  intro hsum
  apply endpoint_cubic_no_three_AP k a h hk hh hend
  exact (buffered_selected_row_sums_iff k 3 z a h 3 (by omega) (by omega) hz
    (by omega) (by simpa using hend)).mp hsum

/-- At each positive index the power buffer divides `n/i`; the factor
`(k-1)!` supplies the division by `i`. -/
theorem buffer_power_dvd_ratio (k l z i : ℕ) (hl : 2 ≤ l)
    (hi : 0 < i) (hik : i < k) : z^l ∣ bufferedStart k l z / i := by
  have hiF : i ∣ (k-1).factorial := Nat.dvd_factorial hi (by omega)
  have hiBase : i ∣ factorialStart k l := by
    apply hiF.trans
    exact dvd_pow_self _ (by omega)
  rw [bufferedStart, mul_comm (factorialStart k l) (z^l), Nat.mul_div_assoc (z^l) hiBase]
  exact dvd_mul_right _ _

/-- If the buffer is divisible by `(B!)²`, then every `r<=B` satisfies
`r^(2*l) | n/i`; this is the elementary core of the finite-place Hensel
argument in the report. -/
theorem factorial_buffer_ratio (k l B z i r : ℕ) (hl : 2 ≤ l)
    (hi : 0 < i) (hik : i < k) (hbuf : B.factorial^2 ∣ z)
    (hr : 0 < r) (hrB : r ≤ B) : r^(2*l) ∣ bufferedStart k l z / i := by
  have hrF : r ∣ B.factorial := Nat.dvd_factorial hr hrB
  have hpow : B.factorial^(2*l) ∣ z^l := by
    simpa only [pow_mul] using pow_dvd_pow_of_dvd hbuf l
  exact (pow_dvd_pow_of_dvd hrF (2*l)).trans
    (hpow.trans (buffer_power_dvd_ratio k l z i hl hi hik))

/-- A buffered prime at or beyond the length has zero valuation modulo `l`
in every term: at zero because the buffer is an `l`th power, and at every
other index because the index is smaller than the prime. -/
theorem buffered_large_row (k l z q i : ℕ) (hk : 0 < k) (hl : 2 ≤ l) (hz : 0 < z)
    (hq : q.Prime) (hkq : k ≤ q) (hqz : q ∣ z) (hi : i < k) :
    (padicValNat q (bufferedStart k l z+i) : ZMod l) = 0 := by
  letI : Fact q.Prime := ⟨hq⟩
  by_cases hi0 : i = 0
  · subst i
    have hFnd : ¬q ∣ (k-1).factorial := by
      rw [hq.dvd_factorial]
      omega
    have hFval : padicValNat q (k-1).factorial = 0 :=
      padicValNat.eq_zero_of_not_dvd hFnd
    rw [Nat.add_zero, bufferedStart,
      padicValNat.mul (factorial_start_pos k l).ne' (pow_ne_zero _ hz.ne'),
      factorialStart, padicValNat.pow, padicValNat.pow, hFval]
    simp
  · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
    have hqid : ¬q ∣ i := Nat.not_dvd_of_pos_of_lt hipos (by omega)
    have hqpow : q ∣ z^l := dvd_pow hqz (by omega)
    have hqN : q ∣ bufferedStart k l z := dvd_mul_of_dvd_right hqpow _
    have hqsum : ¬q ∣ bufferedStart k l z+i := by
      intro hdiv
      exact hqid ((Nat.dvd_add_iff_right hqN).mpr hdiv)
    rw [padicValNat.eq_zero_of_not_dvd hqsum]
    simp

/-- One common positive primitive AP passes all small-prime balance tests
and all individual large-prime valuation tests through an arbitrary bound.
Its small-prime rank is as large as it can possibly be. -/
theorem finite_prime_buffer (k p B E : ℕ) [Fact p.Prime]
    (hk : 0 < k) (hE : 0 < E) :
    let n := bufferedStart k p (B.factorial^E)
    0 < n ∧ n.Coprime 1 ∧
      Erdos672RankZeroSum.apValueRank k n 1 p = (Nat.primesBelow k).card ∧
      (∀ r : Nat.primesBelow k,
        ∑ i ∈ Finset.range k, (padicValNat r.val (n+i) : ZMod p) = 0) ∧
      (∀ q, q.Prime → k ≤ q → q ≤ B → ∀ i < k,
        (padicValNat q (n+i) : ZMod p) = 0) := by
  dsimp only
  have hz : 0 < B.factorial^E := pow_pos (Nat.factorial_pos _) _
  refine ⟨buffered_pos k p _ hz, Nat.coprime_one_right _, buffered_rank k p _ hk hz,
    buffered_balanced k p _ hk (Fact.out : p.Prime).two_le hz, ?_⟩
  intro q hq hkq hqB i hi
  have hqz : q ∣ B.factorial^E :=
    dvd_pow (Nat.dvd_factorial hq.pos hqB) hE.ne'
  exact buffered_large_row k p _ q i hk (Fact.out : p.Prime).two_le hz hq hkq hqz hi

/-- First-order binomial expansion modulo a square, for every natural exponent. -/
theorem one_add_pow_mod_sq (q l : ℕ) :
    (((1+q)^l : ℕ) : ZMod (q^2)) =
      1+(l : ZMod (q^2))*(q : ZMod (q^2)) := by
  have hqq : (q : ZMod (q^2)) * (q : ZMod (q^2)) = 0 := by
    rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  have hpow (n : ℕ) : (1+(q : ZMod (q^2)))^n =
      1+(n : ZMod (q^2))*(q : ZMod (q^2)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        (1+(q : ZMod (q^2)))^(n+1) =
            (1+(q : ZMod (q^2)))^n * (1+(q : ZMod (q^2))) := pow_succ _ _
        _ = (1+(n : ZMod (q^2))*(q : ZMod (q^2))) * (1+(q : ZMod (q^2))) := by rw [ih]
        _ = 1+((n : ZMod (q^2))+1)*(q : ZMod (q^2)) +
            (n : ZMod (q^2))*((q : ZMod (q^2))*(q : ZMod (q^2))) := by ring
        _ = _ := by rw [hqq]; simp
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hpow l

/-- A root at a prime stays a root when the power buffer is multiplied by
`1+q`. -/
theorem lifted_root_divisible (q l N : ℕ) (hroot : q ∣ N+1) :
    q ∣ N*(1+q)^l+1 := by
  have h0 : (((N+1 : ℕ) : ZMod q)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hroot
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa [ZMod.natCast_self] using h0

/-- A root at a prime bigger than the exponent can be made simple by one
of two lifts, without destroying any prime divisors of the buffer. -/
theorem simple_root_one_of_two (q l N : ℕ) (hq : q.Prime) (hl : 0 < l) (hlq : l < q) :
    ¬q^2 ∣ N+1 ∨ ¬q^2 ∣ N*(1+q)^l+1 := by
  by_cases h0 : q^2 ∣ N+1
  · right
    intro h1
    have hc0 : (N : ZMod (q^2)) + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (ZMod.natCast_eq_zero_iff (N+1) (q^2)).mpr h0
    have hc1 : (N : ZMod (q^2)) *
        (((1+q)^l : ℕ) : ZMod (q^2)) + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
        (ZMod.natCast_eq_zero_iff (N*(1+q)^l+1) (q^2)).mpr h1
    rw [one_add_pow_mod_sq] at hc1
    have hN : (N : ZMod (q^2)) = -1 := by
      exact eq_neg_of_add_eq_zero_left hc0
    rw [hN] at hc1
    have hprod : (l : ZMod (q^2))*(q : ZMod (q^2)) = 0 := by
      linear_combination -hc1
    have hdiv : q^2 ∣ l*q := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simpa only [Nat.cast_mul] using hprod
    have hqdl : q ∣ l := by
      rw [pow_two] at hdiv
      exact (Nat.mul_dvd_mul_iff_right hq.pos).mp hdiv
    exact (Nat.not_dvd_of_pos_of_lt (by omega) hlq) hqdl
  · exact Or.inl h0

/-- Divisible exactly once is valuation one. -/
theorem val_one_of_dvd_not_sq (q A : ℕ) (hq : q.Prime) (hA : 0 < A)
    (hdiv : q ∣ A) (hndiv : ¬q^2 ∣ A) : padicValNat q A = 1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have hlo : 1 ≤ padicValNat q A := (padicValNat_dvd_iff_le hA.ne').mp (by simpa using hdiv)
  have hhi : ¬2 ≤ padicValNat q A := by
    intro h
    exact hndiv ((padicValNat_dvd_iff_le hA.ne').mpr h)
  omega

/-- For any exponent and any prescribed finite prime bound, choose a power
buffer with a prime above that bound appearing exactly once in the term at
index one. The buffer retains the chosen factorial power as a factor. -/
theorem exists_simple_escaping_prime (k l B E : ℕ)
    (_hk : 2 ≤ k) (hl : 2 ≤ l) (hE : 0 < E) :
    ∃ z q : ℕ, 0 < z ∧ B.factorial^E ∣ z ∧ q.Prime ∧ B < q ∧ k < q ∧ l < q ∧
      padicValNat q (bufferedStart k l z+1) = 1 := by
  let M := max B (max k l)
  let z0 := M.factorial^E
  let N0 := bufferedStart k l z0
  have hBM : B ≤ M := le_max_left _ _
  have hkM : k ≤ M := (le_max_left k l).trans (le_max_right B (max k l))
  have hlM : l ≤ M := (le_max_right k l).trans (le_max_right B (max k l))
  have hz0 : 0 < z0 := pow_pos (Nat.factorial_pos _) _
  have hN0 : 0 < N0 := buffered_pos k l z0 hz0
  obtain ⟨q,hq,hqroot⟩ := Nat.exists_prime_and_dvd (show N0+1 ≠ 1 by omega)
  have hqM : M < q := by
    by_contra! hqle
    have hqz : q ∣ z0 := by
      dsimp [z0]
      exact dvd_pow (Nat.dvd_factorial hq.pos hqle) hE.ne'
    have hqN : q ∣ N0 := by
      dsimp [N0,bufferedStart]
      exact dvd_mul_of_dvd_right (dvd_pow hqz (by omega)) _
    have hq1 : q ∣ 1 := (Nat.dvd_add_iff_right hqN).mpr hqroot
    exact hq.not_dvd_one hq1
  have hbl : B.factorial^E ∣ z0 := by
    dsimp [z0]
    exact pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial hBM) E
  let z1 := z0*(1+q)
  have hz1 : 0 < z1 := by dsimp [z1]; positivity
  have hz1buf : B.factorial^E ∣ z1 := dvd_mul_of_dvd_left hbl _
  have hN1 : bufferedStart k l z1 = N0*(1+q)^l := by
    dsimp [z1,N0,bufferedStart]
    rw [mul_pow]
    ring
  rcases simple_root_one_of_two q l N0 hq (by omega) (by omega) with hsimple | hsimple
  · refine ⟨z0,q,hz0,hbl,hq,by omega,by omega,by omega,?_⟩
    exact val_one_of_dvd_not_sq q (N0+1) hq (by omega) hqroot hsimple
  · refine ⟨z1,q,hz1,hz1buf,hq,by omega,by omega,by omega,?_⟩
    rw [hN1]
    apply val_one_of_dvd_not_sq q _ hq (by positivity) _ hsimple
    exact lifted_root_divisible q l N0 hqroot

/-- If a prime at least the length divides the term at index one exactly
once, it appears exactly once in the full product. -/
theorem simple_term_gives_simple_product (k n q : ℕ) (hk : 2 ≤ k) (hn : 0 < n)
    (hq : q.Prime) (hkq : k ≤ q) (hv : padicValNat q (n+1) = 1) :
    padicValNat q (∏ i ∈ Finset.range k, (n+i)) = 1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have hqN1 : q ∣ n+1 := by
    have h := (padicValNat_dvd_iff_le (by omega : n+1 ≠ 0)).mpr
      (show 1 ≤ padicValNat q (n+1) by rw [hv])
    simpa using h
  have hval0 (j : ℕ) (hjk : j < k) (hj1 : j ≠ 1) : padicValNat q (n+j) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hdiv
    by_cases hj0 : j = 0
    · have hqn : q ∣ n := by simpa [hj0] using hdiv
      have hq1 : q ∣ 1 := (Nat.dvd_add_iff_right hqn).mpr hqN1
      exact hq.not_dvd_one hq1
    · have hd : q ∣ j-1 := by
        have hsub := Nat.dvd_sub hdiv hqN1
        have he : n+j-(n+1) = j-1 := by omega
        simpa only [he] using hsub
      exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hd
  have hterm : ∀ i ∈ Finset.range k, n+i ≠ 0 := by intro i hi; omega
  have hfac := Nat.factorization_prod_apply (p := q) hterm
  simp only [Nat.factorization_def _ hq] at hfac
  calc
    _ = ∑ i ∈ Finset.range k, padicValNat q (n+i) := hfac
    _ = padicValNat q (n+1) := by
      apply Finset.sum_eq_single 1
      · intro j hj hj1
        exact hval0 j (Finset.mem_range.mp hj) hj1
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (by omega))).elim
    _ = 1 := hv

/-- For all exponents, one genuine primitive progression simultaneously
has endpoint rows, passes every large-prime valuation test through `B`,
and fails the perfect-power condition at a prime above `B`.
The factorial divisor in its power buffer is as strong as prescribed. -/
theorem escaping_prime_countermodel (k l B E : ℕ)
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hE : 0 < E) :
    ∃ z q : ℕ, let n := bufferedStart k l z
      0 < z ∧ B.factorial^E ∣ z ∧ 0 < n ∧ n.Coprime 1 ∧ q.Prime ∧
      B < q ∧ k < q ∧ l < q ∧
      (∀ i < k, ∀ r : Nat.primesBelow k,
        (padicValNat r.val (n+i) : ZMod l) = endpointColumn k l i r) ∧
      (∀ r, r.Prime → k ≤ r → r ≤ B → ∀ i < k,
        (padicValNat r (n+i) : ZMod l) = 0) ∧
      padicValNat q (∏ i ∈ Finset.range k, (n+i)) = 1 ∧
      (∀ w : ℕ, (∏ i ∈ Finset.range k, (n+i)) ≠ w^l) := by
  obtain ⟨z,q,hz,hbuf,hq,hBq,hkq,hlq,hval⟩ :=
    exists_simple_escaping_prime k l B E hk hl hE
  let n := bufferedStart k l z
  have hn : 0 < n := buffered_pos k l z hz
  have hprod : padicValNat q (∏ i ∈ Finset.range k, (n+i)) = 1 :=
    simple_term_gives_simple_product k n q hk hn hq (by omega) hval
  refine ⟨z,q,hz,hbuf,hn,Nat.coprime_one_right _,hq,hBq,hkq,hlq,?_,?_,hprod,?_⟩
  · intro i hi r
    exact buffered_matches k l z i (by omega) hl hz hi r
  · intro r hr hkr hrB i hi
    have hrbuf : r ∣ B.factorial^E :=
      dvd_pow (Nat.dvd_factorial hr.pos hrB) hE.ne'
    exact buffered_large_row k l z r i (by omega) hl hz hr hkr (hrbuf.trans hbuf) hi
  · intro w heq
    letI : Fact q.Prime := ⟨hq⟩
    have hvaleq := congrArg (padicValNat q) heq
    rw [hprod,padicValNat.pow] at hvaleq
    have hdiv : l ∣ 1 := by
      rw [hvaleq]
      exact dvd_mul_right _ _
    have hle := Nat.le_of_dvd (by decide : 0 < (1:ℕ)) hdiv
    omega

/-- Every small prime, and every large prime dividing the buffer, has
product valuation divisible by the exponent. -/
theorem buffered_product_valuation (k l z r : ℕ)
    (hk : 0 < k) (hl : 2 ≤ l) (hz : 0 < z) (hr : r.Prime)
    (hallowed : r < k ∨ r ∣ z) :
    (padicValNat r (∏ i ∈ Finset.range k, (bufferedStart k l z+i)) : ZMod l) = 0 := by
  have hn : 0 < bufferedStart k l z := buffered_pos k l z hz
  have hterm : ∀ i ∈ Finset.range k, bufferedStart k l z+i ≠ 0 := by intro i hi; omega
  have hfac := Nat.factorization_prod_apply (p := r) hterm
  simp only [Nat.factorization_def _ hr] at hfac
  rw [hfac, Nat.cast_sum]
  by_cases hrk : r < k
  · exact buffered_balanced k l z hk hl hz ⟨r, Nat.mem_primesBelow.mpr ⟨hrk,hr⟩⟩
  · have hrz : r ∣ z := hallowed.resolve_left hrk
    apply Finset.sum_eq_zero
    intro i hi
    exact buffered_large_row k l z r i hk hl hz hr (by omega) hrz (Finset.mem_range.mp hi)

/-- When the exponent is prime the escaped-prime examples have maximal rank. -/
theorem escaping_prime_countermodel_full_rank (k p B E : ℕ) [Fact p.Prime]
    (hk : 2 ≤ k) (hE : 0 < E) :
    ∃ z q : ℕ, let n := bufferedStart k p z
      0 < z ∧ B.factorial^E ∣ z ∧ 0 < n ∧ n.Coprime 1 ∧ q.Prime ∧ B < q ∧
      Erdos672RankZeroSum.apValueRank k n 1 p = (Nat.primesBelow k).card ∧
      (∀ r : Nat.primesBelow k,
        ∑ i ∈ Finset.range k, (padicValNat r.val (n+i) : ZMod p) = 0) ∧
      (∀ r, r.Prime → k ≤ r → r ≤ B → ∀ i < k,
        (padicValNat r (n+i) : ZMod p) = 0) ∧
      (∀ r, r.Prime → r ≤ B → p ∣ padicValNat r (∏ i ∈ Finset.range k, (n+i))) ∧
      padicValNat q (∏ i ∈ Finset.range k, (n+i)) = 1 ∧
      (∀ w : ℕ, (∏ i ∈ Finset.range k, (n+i)) ≠ w^p) := by
  obtain ⟨z,q,hz,hbuf,hn,hcop,hq,hBq,hkq,hpq,hsmall,hlarge,hval,hnopow⟩ :=
    escaping_prime_countermodel k p B E hk (Fact.out : p.Prime).two_le hE
  refine ⟨z,q,hz,hbuf,hn,hcop,hq,hBq,buffered_rank k p z (by omega) hz,?_,hlarge,?_,hval,hnopow⟩
  · exact buffered_balanced k p z (by omega) (Fact.out : p.Prime).two_le hz
  · intro r hr hrB
    have hrbuf : r ∣ B.factorial^E :=
      dvd_pow (Nat.dvd_factorial hr.pos hrB) hE.ne'
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    exact buffered_product_valuation k p z r (by omega) (Fact.out : p.Prime).two_le
      hz hr (Or.inr (hrbuf.trans hbuf))

#print axioms buffered_selected_row_sums_iff
#print axioms buffered_square_no_four_AP
#print axioms buffered_cubic_no_three_AP
#print axioms buffer_power_dvd_ratio
#print axioms factorial_buffer_ratio
#print axioms buffered_product_valuation
#print axioms simple_term_gives_simple_product
#print axioms escaping_prime_countermodel
#print axioms escaping_prime_countermodel_full_rank
#print axioms exists_simple_escaping_prime
#print axioms one_add_pow_mod_sq
#print axioms simple_root_one_of_two
#print axioms buffered_matches
#print axioms buffered_rank
#print axioms buffered_large_row
#print axioms finite_prime_buffer
end Erdos672EscapingPrimes

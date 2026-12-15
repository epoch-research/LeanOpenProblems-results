import Submission.Erdos975StrongModel
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.Chebyshev

/-!
# Finite arithmetic for a cubic-root-matching countermodel

The accompanying analytic construction uses the smooth part of the Selmer
cubic, large replacement primes, and weighted greedy rounding.  This file
checks the finite factorization, congruence, and divisor-count steps only;
the polynomial sieve and prime-in-progressions arguments are not formalized.
-/

open Filter
open scoped Topology

namespace Erdos975LocalModel

/-- Product of the prime factors of `m` at most `B`, with multiplicities. -/
def smoothPart (B m : ℕ) : ℕ :=
  (m.primeFactorsList.filter fun p ↦ p ≤ B).prod

/-- Complementary product of the prime factors of `m` above `B`. -/
def roughPart (B m : ℕ) : ℕ :=
  (m.primeFactorsList.filter fun p ↦ B < p).prod

/-- The smooth and rough parts multiply to the original positive integer. -/
theorem split_parts (B m : ℕ) (hm : m ≠ 0) :
    smoothPart B m * roughPart B m = m := by
  have h := List.prod_map_filter_mul_prod_map_filter_not
    (fun p : ℕ ↦ p ≤ B) id m.primeFactorsList
  have h' : smoothPart B m * roughPart B m = m.primeFactorsList.prod := by
    simpa [smoothPart, roughPart, not_le] using h
  exact h'.trans (Nat.prod_primeFactorsList hm)

/-- The smooth part is positive even for the empty factor list. -/
theorem smoothPart_pos (B m : ℕ) : 0 < smoothPart B m := by
  unfold smoothPart
  apply List.prod_pos
  intro p hp
  have hp' := (List.mem_filter.mp hp).1
  exact (Nat.prime_of_mem_primeFactorsList hp').pos

/-- Every number at most the cutoff is coprime to the rough part. -/
theorem small_coprime_rough (B m d : ℕ) (hd : 0 < d) (hdb : d ≤ B) :
    d.Coprime (roughPart B m) := by
  unfold roughPart
  apply Nat.coprime_list_prod_right_iff.mpr
  intro p hp
  have hp' := List.mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactorsList hp'.1
  have hbig : B < p := by simpa using hp'.2
  exact Erdos975Model.coprime_of_lt_prime hd hprime (lt_of_le_of_lt hdb hbig)

/-- Extracting the smooth part preserves *all* divisibility tests up to `B`. -/
theorem smoothPart_divisibility (B m d : ℕ) (hm : m ≠ 0)
    (hd : 0 < d) (hdb : d ≤ B) :
    d ∣ smoothPart B m ↔ d ∣ m := by
  constructor
  · intro h
    have h' : d ∣ smoothPart B m * roughPart B m := dvd_mul_of_dvd_left h _
    simpa only [split_parts B m hm] using h'
  · intro h
    have h' : d ∣ smoothPart B m * roughPart B m := by
      simpa only [split_parts B m hm] using h
    exact (small_coprime_rough B m d hd hdb).dvd_of_dvd_mul_right h'

/-- The rough part is coprime to every integer whose prime factors are at
most the cutoff.  This permits value congruences modulo a large smooth lcm. -/
theorem smooth_modulus_coprime_rough (B m M : ℕ)
    (hM : M ∈ Nat.smoothNumbers (B + 1)) : M.Coprime (roughPart B m) := by
  unfold roughPart
  apply Nat.coprime_list_prod_right_iff.mpr
  intro p hp
  have hp' := List.mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactorsList hp'.1
  have hbig : B < p := by simpa using hp'.2
  apply (Nat.Prime.coprime_iff_not_dvd hprime).mpr ?_ |>.symm
  intro hdiv
  have hlt := Nat.mem_smoothNumbers'.mp hM p hprime hdiv
  omega

/-- The least common multiple of `1,...,b` has no prime factor above `b`. -/
theorem lcmUpto_smooth (b : ℕ) : b.lcmUpto ∈ Nat.smoothNumbers (b + 1) := by
  apply Nat.mem_smoothNumbers'.mpr
  intro p hp hdiv
  have hfac : p ∣ b.factorial := dvd_trans hdiv (Nat.lcmUpto_dvd_factorial b)
  have hle := hp.dvd_factorial.mp hfac
  omega

/-- A replacement by one large prime keeps all small divisibility tests. -/
theorem one_prime_local_divisibility (B m d p : ℕ) (hm : m ≠ 0)
    (hd : 0 < d) (hdb : d ≤ B) (hp : p.Prime) (hpb : B < p) :
    d ∣ smoothPart B m * p ↔ d ∣ m := by
  have hcop : d.Coprime p := Erdos975Model.coprime_of_lt_prime hd hp (by omega)
  constructor
  · intro h
    exact (smoothPart_divisibility B m d hm hd hdb).mp (hcop.dvd_of_dvd_mul_right h)
  · intro h
    exact dvd_mul_of_dvd_left ((smoothPart_divisibility B m d hm hd hdb).mpr h) _

/-- Two replacement primes keep the same complete triangular range of tests. -/
theorem two_prime_local_divisibility (B m d p q : ℕ) (hm : m ≠ 0)
    (hd : 0 < d) (hdb : d ≤ B) (hp : p.Prime) (hq : q.Prime)
    (hpb : B < p) (hqb : B < q) :
    d ∣ smoothPart B m * (p * q) ↔ d ∣ m := by
  have hcp : d.Coprime p := Erdos975Model.coprime_of_lt_prime hd hp (by omega)
  have hcq : d.Coprime q := Erdos975Model.coprime_of_lt_prime hd hq (by omega)
  constructor
  · intro h
    exact (smoothPart_divisibility B m d hm hd hdb).mp
      ((hcp.mul_right hcq).dvd_of_dvd_mul_right h)
  · intro h
    exact dvd_mul_of_dvd_left ((smoothPart_divisibility B m d hm hd hdb).mpr h) _

/-- A prime chosen in the rough part's class preserves the full value modulo M. -/
theorem one_prime_value_congruence (B m M p : ℕ) (hm : m ≠ 0)
    (hp : Nat.ModEq M p (roughPart B m)) :
    Nat.ModEq M (smoothPart B m * p) m := by
  have h := hp.mul_left (smoothPart B m)
  simpa only [split_parts B m hm] using h

/-- Two primes in the classes `1` and the rough part also preserve the value. -/
theorem two_prime_value_congruence (B m M p q : ℕ) (hm : m ≠ 0)
    (hp : Nat.ModEq M p 1) (hq : Nat.ModEq M q (roughPart B m)) :
    Nat.ModEq M (smoothPart B m * (p * q)) m := by
  have h : Nat.ModEq M (p * q) (roughPart B m) := by
    simpa using hp.mul hq
  have h' := h.mul_left (smoothPart B m)
  simpa only [split_parts B m hm] using h'

/-- A large prime doubles the divisor count of the smooth part. -/
theorem one_prime_count (B m p : ℕ) (hp : p.Prime) (h : smoothPart B m < p) :
    (smoothPart B m * p).divisors.card = 2 * (smoothPart B m).divisors.card :=
  Erdos975StrongModel.count_single _ _ (smoothPart_pos B m) hp h

/-- Two distinct large primes quadruple that count. -/
theorem two_prime_count (B m p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpbig : smoothPart B m < p) (hqbig : smoothPart B m < q) (hpq : p ≠ q) :
    (smoothPart B m * (p * q)).divisors.card = 4 * (smoothPart B m).divisors.card :=
  Erdos975Model.count_distinct (smoothPart_pos B m) hp hq hpbig hqbig hpq

/-- If a slow switch oscillates while the weight has positive lower and
finite upper bounds, the low and switched normalized sums cannot both
converge. -/
theorem not_both_converge (a b u w e : ℕ → ℝ) (c M : ℝ)
    (hc : 0 < c)
    (hu : ∀ᶠ n in atTop, c ≤ u n ∧ u n ≤ M)
    (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1)
    (he : Tendsto e atTop (𝓝 0))
    (heq : ∀ n, b n = a n + 2 * w n * u n + e n)
    (s0 s1 : ℕ → ℕ) (hs0 : Tendsto s0 atTop atTop) (hs1 : Tendsto s1 atTop atTop)
    (hw0 : Tendsto (fun n ↦ w (s0 n)) atTop (𝓝 0))
    (hw1 : Tendsto (fun n ↦ w (s1 n)) atTop (𝓝 1)) :
    ¬ ((∃ x, Tendsto a atTop (𝓝 x)) ∧ (∃ y, Tendsto b atTop (𝓝 y))) := by
  rintro ⟨⟨x, ha⟩, ⟨y, hb⟩⟩
  have hd : Tendsto (fun n ↦ b n - a n - e n) atTop (𝓝 (y - x)) := by
    simpa using (hb.sub ha).sub he
  have hproduct0 : Tendsto (fun n ↦ 2 * w (s0 n) * u (s0 n)) atTop (𝓝 0) := by
    have hU0 := hs0.eventually hu
    have hnonneg : ∀ᶠ n in atTop, 0 ≤ 2 * w (s0 n) * u (s0 n) := by
      filter_upwards [hU0] with n hn
      have hw' := (hw (s0 n)).1
      have hupos : 0 ≤ u (s0 n) := le_trans hc.le hn.1
      positivity
    have hbound : ∀ᶠ n in atTop, 2 * w (s0 n) * u (s0 n) ≤ 2 * M * w (s0 n) := by
      filter_upwards [hU0] with n hn
      have hw' := (hw (s0 n)).1
      nlinarith
    have hto : Tendsto (fun n ↦ 2 * M * w (s0 n)) atTop (𝓝 0) := by
      simpa using hw0.const_mul (2 * M)
    exact squeeze_zero' hnonneg hbound hto
  have hd0 : Tendsto (fun n ↦ 2 * w (s0 n) * u (s0 n)) atTop (𝓝 (y - x)) := by
    have h := hd.comp hs0
    convert h using 1
    ext n
    dsimp
    rw [heq]
    ring
  have hzero : y - x = 0 := tendsto_nhds_unique hd0 hproduct0
  have hd1 : Tendsto (fun n ↦ 2 * w (s1 n) * u (s1 n)) atTop (𝓝 0) := by
    have h := hd.comp hs1
    rw [hzero] at h
    convert h using 1
    ext n
    dsimp
    rw [heq]
    ring
  have hw1ev : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ w (s1 n) := by
    have h := hw1.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
    exact h.mono (fun n hn ↦ le_of_lt hn)
  have hlower : ∀ᶠ n in atTop, c ≤ 2 * w (s1 n) * u (s1 n) := by
    filter_upwards [hw1ev, hs1.eventually hu] with n hn hn'
    nlinarith
  have hcontra : c ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hd1 hlower
  exact (not_le_of_gt hc) hcontra


#print axioms not_both_converge
#print axioms split_parts
#print axioms smoothPart_pos
#print axioms small_coprime_rough
#print axioms smoothPart_divisibility
#print axioms smooth_modulus_coprime_rough
#print axioms lcmUpto_smooth
#print axioms one_prime_local_divisibility
#print axioms two_prime_local_divisibility
#print axioms one_prime_value_congruence
#print axioms two_prime_value_congruence
#print axioms one_prime_count
#print axioms two_prime_count

end Erdos975LocalModel

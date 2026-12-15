import Submission.Erdos672FiniteVDW
import Submission.Erdos672Reciprocal
import Submission.Erdos672FactorialSecond
import Mathlib.NumberTheory.Bertrand

/-!
# Maximal-rank balanced rows and a shortening obstruction for Erdős 672

This file does **not** prove or disprove the unrestricted conjecture.
For `k > 0`, the endpoint distance rows are balanced and attain the maximum
possible valuation rank.  They are exactly the small-prime rows of an
explicit positive primitive progression with step one, whose product is
not asserted to be a power.  This progression has no zero-sum four-index
AP at exponent 2 or three-index AP at exponent 3.  In general, forcing a
zero-sum `m`-AP in these examples for all sufficiently large lengths is
*equivalent* to an actual primitive `(m,p)` witness when `3 ≤ m` and `p ∣ m`.

The all-local coefficient model and the asymptotic coloring comparison
explained in the accompanying report are paper arguments, not formalized
here.  The imported specification's admitted declarations are not used.
-/
set_option maxHeartbeats 0
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open Finset
namespace Erdos672RowBarrier

/-- The balanced zero-center prime-valuation profile. -/
def endpointColumn (k l : ℕ) (i : ℕ) (r : Nat.primesBelow k) : ZMod l :=
  Erdos672PrimeRows.distanceRow r.val k l 0 i

/-- All endpoint rows add to zero. -/
theorem endpoint_balanced (k l : ℕ) (hk : 0 < k) (r : Nat.primesBelow k) :
    ∑ i ∈ Finset.range k, endpointColumn k l i r = 0 := by
  classical
  let f : ℕ → ZMod l := fun i => (padicValNat r.val (Nat.dist i 0) : ZMod l)
  have h0 : (0:ℕ) ∈ Finset.range k := Finset.mem_range.mpr hk
  have heq := Finset.add_sum_erase (Finset.range k) (fun i => endpointColumn k l i r) h0
  have hrest : (∑ i ∈ (Finset.range k).erase 0, endpointColumn k l i r) =
      ∑ i ∈ (Finset.range k).erase 0, f i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    simp [endpointColumn, Erdos672PrimeRows.distanceRow, hi0, f]
  rw [hrest] at heq
  have hcenter : endpointColumn k l 0 r = -(∑ i ∈ (Finset.range k).erase 0, f i) := by
    simp [endpointColumn, Erdos672PrimeRows.distanceRow, f]
  rw [hcenter, neg_add_cancel] at heq
  exact heq.symm

/-- At a prime index the endpoint column is the corresponding unit vector. -/
theorem endpoint_prime_column (k l : ℕ) (r : Nat.primesBelow k) :
    endpointColumn k l r.val = Pi.single r 1 := by
  classical
  funext q
  have hr : r.val.Prime := (Nat.mem_primesBelow.mp r.property).2
  have hq : q.val.Prime := (Nat.mem_primesBelow.mp q.property).2
  letI : Fact r.val.Prime := ⟨hr⟩
  letI : Fact q.val.Prime := ⟨hq⟩
  have hr0 : r.val ≠ 0 := hr.ne_zero
  by_cases h : q = r
  · subst q
    simp [endpointColumn, Erdos672PrimeRows.distanceRow, Nat.dist, hr0, padicValNat_self]
  · have hv : q.val ≠ r.val := by
      intro he
      exact h (Subtype.ext he)
    have hz : padicValNat q.val r.val = 0 := padicValNat_primes hv
    simp [endpointColumn, Erdos672PrimeRows.distanceRow, Nat.dist, hr0, hz, h]

/-- The endpoint profile spans the whole valuation space. -/
theorem endpoint_span_top (k l : ℕ) :
    Submodule.span (ZMod l)
      (endpointColumn k l '' (Finset.range k : Set ℕ)) = ⊤ := by
  classical
  apply top_unique
  rw [← (Pi.basisFun (ZMod l) (Nat.primesBelow k)).span_eq]
  apply Submodule.span_mono
  rintro x ⟨r,rfl⟩
  rw [Pi.basisFun_apply, ← endpoint_prime_column]
  apply Set.mem_image_of_mem
  exact Finset.mem_range.mpr (Nat.mem_primesBelow.mp r.property).1

/-- The maximum possible rank is attained for all primes and all lengths. -/
theorem endpoint_full_rank (k l : ℕ) [Fact l.Prime] :
    Erdos672RankZeroSum.valueRank l (Finset.range k) (endpointColumn k l) =
      (Nat.primesBelow k).card := by
  classical
  unfold Erdos672RankZeroSum.valueRank
  rw [endpoint_span_top]
  simp [Module.finrank_fintype_fun_eq_card]

/-- The center entry is minus the valuation of the endpoint factorial. -/
theorem endpoint_zero_eq_factorial (k l : ℕ) (hk : 0 < k)
    (r : Nat.primesBelow k) :
    endpointColumn k l 0 r = -(padicValNat r.val (k-1).factorial : ZMod l) := by
  classical
  have hr : r.val.Prime := (Nat.mem_primesBelow.mp r.property).2
  have hsum : (∑ i ∈ Finset.range k, padicValNat r.val i) =
      padicValNat r.val (k-1).factorial := by
    rcases k with _ | k
    · omega
    · simp [Finset.sum_range_succ', ← Erdos672FactorialSecond.factorial_valuation_sum hr]
  have hzero : (0:ℕ) ∈ Finset.range k := Finset.mem_range.mpr hk
  have he := Finset.sum_erase_add (Finset.range k) (fun i => padicValNat r.val i) hzero
  simp only [padicValNat_zero_right, add_zero] at he
  have he' : (∑ i ∈ (Finset.range k).erase 0, padicValNat r.val i) =
      padicValNat r.val (k-1).factorial := he.trans hsum
  simp [endpointColumn, Erdos672PrimeRows.distanceRow, Nat.dist_zero_right, ← Nat.cast_sum, he']

/-- A concrete positive primitive AP whose small rows are the endpoint profile. -/
def factorialStart (k l : ℕ) : ℕ := ((k-1).factorial)^(2*l-1)

/-- The start is positive, and the step one is automatically coprime. -/
theorem factorial_start_pos (k l : ℕ) : 0 < factorialStart k l := by
  simp [factorialStart, Nat.factorial_pos]

/-- Away from zero, all small-prime valuations of the AP equal those of the indices. -/
theorem factorial_start_distance (k l i : ℕ) (hk : 0 < k) (hl : 2 ≤ l)
    (hi : 0 < i) (hik : i < k) (r : Nat.primesBelow k) :
    padicValNat r.val (factorialStart k l+i) = padicValNat r.val i := by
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
  have hNval : padicValNat r.val (factorialStart k l) =
      (2*l-1)*padicValNat r.val (k-1).factorial := by
    simp [factorialStart, padicValNat.pow]
  have hlt : padicValNat r.val i < padicValNat r.val (factorialStart k l) := by
    rw [hNval]
    have hexp : 2 ≤ 2*l-1 := by omega
    nlinarith
  have hiq : (i:ℚ) ≠ 0 := by exact_mod_cast hi.ne'
  have hNq : (factorialStart k l : ℚ) ≠ 0 := by exact_mod_cast (factorial_start_pos k l).ne'
  have hsumq : (i:ℚ)+(factorialStart k l:ℚ) ≠ 0 := by positivity
  have hltq : padicValRat r.val (i:ℚ) < padicValRat r.val (factorialStart k l:ℚ) := by
    simpa only [padicValRat.of_nat, Nat.cast_lt] using hlt
  have heq := padicValRat.add_eq_of_lt hsumq hiq hNq hltq
  rw [← Nat.cast_add, padicValRat.of_nat, padicValRat.of_nat] at heq
  have heq' : padicValNat r.val (i+factorialStart k l) = padicValNat r.val i := by
    exact_mod_cast heq
  simpa [Nat.add_comm] using heq'

/-- Every small-prime row of this actual AP is exactly the endpoint profile. -/
theorem factorial_start_matches (k l i : ℕ) (hk : 0 < k) (hl : 2 ≤ l)
    (hi : i < k) (r : Nat.primesBelow k) :
    (padicValNat r.val (factorialStart k l+i) : ZMod l) = endpointColumn k l i r := by
  have hr : r.val.Prime := (Nat.mem_primesBelow.mp r.property).2
  letI : Fact r.val.Prime := ⟨hr⟩
  by_cases hi0 : i = 0
  · subst i
    rw [Nat.add_zero, endpoint_zero_eq_factorial k l hk r]
    simp only [factorialStart, padicValNat.pow, Nat.cast_mul]
    have hexp : ((2*l-1 : ℕ) : ZMod l) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2*l)]
      simp
    rw [hexp]
    ring
  · have hpos : 0 < i := Nat.pos_of_ne_zero hi0
    rw [factorial_start_distance k l i hk hl hpos hi r]
    simp [endpointColumn, Erdos672PrimeRows.distanceRow, hi0, Nat.dist_zero_right]

/-- Thus row-balance holds for an actual, positive coprime AP even though
no assertion is made that the entire product is a perfect power. -/
theorem factorial_start_balanced (k l : ℕ) (hk : 0 < k) (hl : 2 ≤ l)
    (r : Nat.primesBelow k) :
    ∑ i ∈ Finset.range k, (padicValNat r.val (factorialStart k l+i) : ZMod l) = 0 := by
  calc
    _ = ∑ i ∈ Finset.range k, endpointColumn k l i r := by
      apply Finset.sum_congr rfl
      intro i hi
      exact factorial_start_matches k l i hk hl (Finset.mem_range.mp hi) r
    _ = 0 := endpoint_balanced k l hk r

/-- The concrete primitive AP achieves maximum small-prime valuation rank. -/
theorem factorial_start_rank (k l : ℕ) [Fact l.Prime] (hk : 0 < k) :
    Erdos672RankZeroSum.apValueRank k (factorialStart k l) 1 l =
      (Nat.primesBelow k).card := by
  classical
  have hl : 2 ≤ l := (Fact.out : l.Prime).two_le
  have himage : (fun i : ℕ => fun r : Nat.primesBelow k =>
      (padicValNat r.val (factorialStart k l+i*1) : ZMod l)) '' (Finset.range k : Set ℕ) =
      endpointColumn k l '' (Finset.range k : Set ℕ) := by
    apply Set.image_congr
    intro i hi
    funext r
    simpa using factorial_start_matches k l i hk hl (Finset.mem_range.mp hi) r
  unfold Erdos672RankZeroSum.apValueRank Erdos672RankZeroSum.valueRank
  rw [himage]
  change Erdos672RankZeroSum.valueRank l (Finset.range k) (endpointColumn k l) = _
  exact endpoint_full_rank k l

/-- Arbitrarily long actual positive primitive APs can satisfy every
small-prime balance equation while their valuation rank is arbitrarily large.
These examples are not asserted to have a perfect-power total product. -/
theorem balanced_primitive_rank_unbounded (p R K : ℕ) [Fact p.Prime] :
    ∃ k n d : ℕ, K ≤ k ∧ 0 < n ∧ 0 < d ∧ n.Coprime d ∧
      R ≤ Erdos672RankZeroSum.apValueRank k n d p ∧
      ∀ r : Nat.primesBelow k,
        ∑ i ∈ Finset.range k, (padicValNat r.val (n+i*d) : ZMod p) = 0 := by
  have hevent := (Filter.tendsto_atTop.mp Nat.tendsto_primeCounting') R
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp hevent
  let k := max B (max K 1)
  have hkB : B ≤ k := le_max_left _ _
  have hkK : K ≤ k := (le_max_left K 1).trans (le_max_right B (max K 1))
  have hk : 0 < k := by
    have := (le_max_right K 1).trans (le_max_right B (max K 1))
    omega
  refine ⟨k,factorialStart k p,1,hkK,factorial_start_pos k p,by omega,
    Nat.coprime_one_right _, ?_, ?_⟩
  · rw [factorial_start_rank k p hk, Nat.primesBelow_card_eq_primeCounting']
    exact hB k hkB
  · intro r
    simpa using factorial_start_balanced k p hk (Fact.out : p.Prime).two_le r

/-- For a set avoiding the center, vanishing of the endpoint rows is exactly
that the product of the indices is an `l`th power. -/
theorem endpoint_zero_sums_iff_index_product_power (k l : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range k) (h0 : 0 ∉ s) :
    (∀ r : Nat.primesBelow k, ∑ i ∈ s, endpointColumn k l i r = 0) ↔
      ∃ z : ℕ, (∏ i ∈ s, i) = z^l := by
  classical
  have hpos (i : ℕ) (hi : i ∈ s) : 0 < i := by
    have : i ≠ 0 := by intro he; subst i; contradiction
    exact Nat.pos_of_ne_zero this
  have hprod0 : (∏ i ∈ s, i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact (hpos i hi).ne'
  have hval (r : ℕ) (hr : r.Prime) :
      padicValNat r (∏ i ∈ s, i) = ∑ i ∈ s, padicValNat r i := by
    have hh := Nat.factorization_prod_apply (p := r) (S := s) (g := id)
      (by intro i hi; exact (hpos i hi).ne')
    simpa [Nat.factorization_def _ hr] using hh
  have hcolumn (r : Nat.primesBelow k) :
      (∑ i ∈ s, endpointColumn k l i r) =
        (padicValNat r.val (∏ i ∈ s, i) : ZMod l) := by
    have hr : r.val.Prime := (Nat.mem_primesBelow.mp r.property).2
    rw [hval r.val hr, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi0 : i ≠ 0 := (hpos i hi).ne'
    simp [endpointColumn, Erdos672PrimeRows.distanceRow, hi0, Nat.dist_zero_right]
  constructor
  · intro hsum
    apply Erdos672ZeroSum.power_of_valuation_congruences hprod0
    intro r hr
    by_cases hrk : r < k
    · have hh := hsum ⟨r, Nat.mem_primesBelow.mpr ⟨hrk,hr⟩⟩
      simpa [hcolumn] using hh
    · rw [hval r hr, Nat.cast_sum]
      apply Finset.sum_eq_zero
      intro i hi
      have hik : i < k := Finset.mem_range.mp (hs hi)
      have hrgt : i < r := by omega
      have hv0 : padicValNat r i = 0 :=
        padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (hpos i hi) hrgt)
      simp [hv0]
  · rintro ⟨z,hz⟩ r
    rw [hcolumn, hz]
    have hr : r.val.Prime := (Nat.mem_primesBelow.mp r.property).2
    letI : Fact r.val.Prime := ⟨hr⟩
    simp [padicValNat.pow, Nat.cast_mul]

/-- In a balanced profile a set has zero row sums exactly when its
complement has zero row sums. -/
theorem endpoint_zero_sums_complement (k l : ℕ) (hk : 0 < k)
    (s : Finset ℕ) (hs : s ⊆ Finset.range k) :
    (∀ r : Nat.primesBelow k, ∑ i ∈ s, endpointColumn k l i r = 0) ↔
    (∀ r : Nat.primesBelow k, ∑ i ∈ Finset.range k \ s, endpointColumn k l i r = 0) := by
  classical
  have heq (r : Nat.primesBelow k) :
      ∑ i ∈ Finset.range k \ s, endpointColumn k l i r =
        -(∑ i ∈ s, endpointColumn k l i r) := by
    rw [Finset.sum_sdiff_eq_sub hs, endpoint_balanced k l hk r, zero_sub]
  constructor <;> intro h r
  · rw [heq r, h r, neg_zero]
  · have hh := h r
    rw [heq r, neg_eq_zero] at hh
    exact hh

/-- If the selected set contains zero, its row sums vanish exactly when
the product of the positive indices in its complement is an `l`th power. -/
theorem endpoint_zero_sums_iff_complement_product_power (k l : ℕ) (hk : 0 < k)
    (s : Finset ℕ) (hs : s ⊆ Finset.range k) (h0 : 0 ∈ s) :
    (∀ r : Nat.primesBelow k, ∑ i ∈ s, endpointColumn k l i r = 0) ↔
      ∃ z : ℕ, (∏ i ∈ Finset.range k \ s, i) = z^l := by
  classical
  have hsub : Finset.range k \ s ⊆ Finset.range k := Finset.sdiff_subset
  have hnot0 : 0 ∉ Finset.range k \ s := by simp [h0]
  exact (endpoint_zero_sums_complement k l hk s hs).trans
    (endpoint_zero_sums_iff_index_product_power k l (Finset.range k \ s) hsub hnot0)

/-- A prime in the upper half of the index interval occurs exactly once
in the endpoint factorial. -/
theorem window_factorial_valuation (k r : ℕ) (hk : 0 < k) (hr : r.Prime)
    (hrk : r < k) (hlarge : k-1 < 2*r) :
    padicValNat r (k-1).factorial = 1 := by
  letI : Fact r.Prime := ⟨hr⟩
  have hle : r ≤ k-1 := by omega
  have hlt : k-1-r < r := by omega
  have hdecomp : k-1 = r*1 + (k-1-r) := by omega
  rw [hdecomp, padicValNat_factorial_mul_add 1 hlt, padicValNat_factorial_mul]
  simp

/-- An upper-half prime divides a positive index below `k` only if the
index is that prime itself. -/
theorem window_prime_dvd_iff (k r i : ℕ) (hr : r.Prime)
    (hi : 0 < i) (hik : i < k) (hlarge : k-1 < 2*r) :
    r ∣ i ↔ i = r := by
  constructor
  · rintro ⟨t,rfl⟩
    have ht : 0 < t := by nlinarith [hr.pos]
    by_cases ht1 : t = 1
    · simp [ht1]
    · have ht2 : 2 ≤ t := by omega
      have hik' : r*t ≤ k-1 := by omega
      nlinarith [hr.pos]
  · rintro rfl
    exact dvd_refl _

/-- At an upper-half prime, the endpoint row consists precisely of a `-1`
at index `0`, a `1` at that prime, and zeros elsewhere. -/
theorem window_row (k l i : ℕ) (hk : 0 < k)
    (r : Nat.primesBelow k) (hlarge : k-1 < 2*r.val) (hi : i < k) :
    endpointColumn k l i r = if i = 0 then -1 else if i = r.val then 1 else 0 := by
  have hr : r.val.Prime := (Nat.mem_primesBelow.mp r.property).2
  have hrk : r.val < k := (Nat.mem_primesBelow.mp r.property).1
  letI : Fact r.val.Prime := ⟨hr⟩
  by_cases hi0 : i = 0
  · subst i
    rw [endpoint_zero_eq_factorial k l hk r,
      window_factorial_valuation k r.val hk hr hrk hlarge]
    simp
  · have hip : 0 < i := Nat.pos_of_ne_zero hi0
    by_cases hir : i = r.val
    · subst i
      simp [endpointColumn, Erdos672PrimeRows.distanceRow, hi0,
        Nat.dist_zero_right, padicValNat_self]
    · have hnot : ¬r.val ∣ i := by
        intro hd
        exact hir ((window_prime_dvd_iff k r.val i hr hip hi hlarge).mp hd)
      have hv : padicValNat r.val i = 0 := padicValNat.eq_zero_of_not_dvd hnot
      simp [endpointColumn, Erdos672PrimeRows.distanceRow, hi0, hir,
        Nat.dist_zero_right, hv]

/-- Every zero-sum index set that contains zero must contain every upper-half
prime. This holds for all prime exponents, not just two or three. -/
theorem window_prime_forced_in_zero_sum (k l : ℕ) [Fact l.Prime]
    (s : Finset ℕ) (hk : 0 < k) (hs : s ⊆ Finset.range k) (hzero : 0 ∈ s)
    (r : Nat.primesBelow k) (hlarge : k-1 < 2*r.val)
    (hsum : ∑ i ∈ s, endpointColumn k l i r = 0) : r.val ∈ s := by
  classical
  by_contra hnot
  have hr : r.val.Prime := (Nat.mem_primesBelow.mp r.property).2
  have hrest : (∑ i ∈ s.erase 0, endpointColumn k l i r) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have his : i ∈ s := (Finset.mem_erase.mp hi).2
    have hik : i < k := Finset.mem_range.mp (hs his)
    have hir : i ≠ r.val := by intro he; subst i; exact hnot his
    rw [window_row k l i hk r hlarge hik]
    simp [hi0,hir]
  have hcenter : endpointColumn k l 0 r = -1 := by
    rw [window_row k l 0 hk r hlarge (by omega)]
    simp
  have heq := Finset.add_sum_erase s (fun i => endpointColumn k l i r) hzero
  rw [hcenter,hrest, add_zero, hsum] at heq
  have hne : (-1 : ZMod l) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  exact hne heq

/-- The upper-half primes occurring as forced entries in a zero-sum set. -/
def windowPrimes (k : ℕ) : Finset ℕ :=
  (Nat.primesBelow k).filter (fun r => k-1 < 2*r)

/-- A zero-sum set containing 0 has size at least one plus the number of
primes in the upper half of the index interval. -/
theorem endpoint_zero_sum_with_zero_card (k l : ℕ) [Fact l.Prime]
    (s : Finset ℕ) (hk : 0 < k) (hs : s ⊆ Finset.range k) (hzero : 0 ∈ s)
    (hsum : ∀ r : Nat.primesBelow k, ∑ i ∈ s, endpointColumn k l i r = 0) :
    (windowPrimes k).card+1 ≤ s.card := by
  classical
  have h0not : 0 ∉ windowPrimes k := by
    intro h
    have hprime := (Nat.mem_primesBelow.mp ((Finset.mem_filter.mp h).1)).2
    exact Nat.not_prime_zero hprime
  have hsub : insert 0 (windowPrimes k) ⊆ s := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hzero
    · have hx' := Finset.mem_filter.mp hx
      exact window_prime_forced_in_zero_sum k l s hk hs hzero ⟨x,hx'.1⟩ hx'.2
        (hsum ⟨x,hx'.1⟩)
  have hcard := Finset.card_le_card hsub
  simpa [Finset.card_insert_of_notMem h0not] using hcard

/-- A selected index arithmetic progression, used only for finite sums. -/
def indexAP (a h m : ℕ) : Finset ℕ :=
  (Finset.range m).image (fun j => a+j*h)

lemma indexAP_injective {a h : ℕ} (hh : 0 < h) :
    Function.Injective (fun j : ℕ => a+j*h) := by
  intro x y heq
  exact Nat.mul_right_cancel hh (Nat.add_left_cancel heq)

lemma indexAP_subset {k a h m : ℕ} (hm : 0 < m)
    (hend : a+(m-1)*h < k) : indexAP a h m ⊆ Finset.range k := by
  intro i hi
  rcases Finset.mem_image.mp hi with ⟨j,hj,rfl⟩
  have hjm := Finset.mem_range.mp hj
  have hle : j ≤ m-1 := by omega
  have hmul := Nat.mul_le_mul_right h hle
  apply Finset.mem_range.mpr
  omega

/-- A short progression starting at zero cannot have all endpoint-row sums
zero. The length bound makes Bertrand's upper-half prime exceed `m-1`. -/
theorem endpoint_origin_AP_not_zero_sums (k l m h : ℕ) [Fact l.Prime]
    (hm : 3 ≤ m) (hh : 0 < h) (hsize : 2*(m-1) ≤ k-1)
    (hend : (m-1)*h < k) :
    ¬ (∀ r : Nat.primesBelow k,
      ∑ j ∈ Finset.range m, endpointColumn k l (j*h) r = 0) := by
  classical
  intro hsum
  have hk : 0 < k := by omega
  let n := (k-1)/2
  have hn : 0 < n := by dsimp [n]; omega
  obtain ⟨r,hr,hrlo,hrhi⟩ := Nat.exists_prime_lt_and_le_two_mul n hn.ne'
  have hrk : r < k := by dsimp [n] at *; omega
  have hlarge : k-1 < 2*r := by dsimp [n] at *; omega
  have hmr : m-1 < r := by dsimp [n] at *; omega
  have hrh : h < r := by
    have hhbound : (m-1)*h ≤ k-1 := by omega
    have hm2 : 2 ≤ m-1 := by omega
    nlinarith
  let r' : Nat.primesBelow k := ⟨r, Nat.mem_primesBelow.mpr ⟨hrk,hr⟩⟩
  let I := indexAP 0 h m
  have hI : I ⊆ Finset.range k := by
    exact indexAP_subset (by omega) (by simpa using hend)
  have hI0 : 0 ∈ I := by
    dsimp [I,indexAP]
    exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),by simp⟩
  have hIsum : ∑ i ∈ I, endpointColumn k l i r' = 0 := by
    dsimp [I,indexAP]
    rw [Finset.sum_image (indexAP_injective (a:=0) hh).injOn]
    simpa using hsum r'
  have hrI : r ∈ I :=
    window_prime_forced_in_zero_sum k l I hk hI hI0 r' hlarge hIsum
  dsimp [I,indexAP] at hrI
  rcases Finset.mem_image.mp hrI with ⟨j,hj,hjr⟩
  simp only [zero_add] at hjr
  have hjm := Finset.mem_range.mp hj
  have hjrlt : j < r := by omega
  have hjpos : 0 < j := by
    by_contra hj0
    have : j = 0 := by omega
    subst j
    simp at hjr
    exact hr.ne_zero hjr.symm
  have hrdiv : r ∣ j*h := hjr ▸ dvd_refl r
  rcases hr.dvd_mul.mp hrdiv with hdj | hdh
  · exact (Nat.not_dvd_of_pos_of_lt hjpos hjrlt) hdj
  · exact (Nat.not_dvd_of_pos_of_lt hh hrh) hdh

/-- For a subprogression starting at a positive index, zero sums in all
endpoint rows force the index-product itself to be a power. -/
theorem endpoint_positive_AP_zero_sums_give_power
    (k l a h m : ℕ) (ha : 0 < a) (hh : 0 < h) (hm : 0 < m)
    (hend : a+(m-1)*h < k)
    (hsum : ∀ r : Nat.primesBelow k,
      ∑ j ∈ Finset.range m, endpointColumn k l (a+j*h) r = 0) :
    ∃ z : ℕ, (∏ j ∈ Finset.range m, (a+j*h)) = z^l := by
  classical
  let I := indexAP a h m
  have hsub : I ⊆ Finset.range k := indexAP_subset hm hend
  have h0 : 0 ∉ I := by
    intro hmem
    dsimp [I,indexAP] at hmem
    rcases Finset.mem_image.mp hmem with ⟨j,hj,heq⟩
    omega
  have hsumI : ∀ r : Nat.primesBelow k, ∑ i ∈ I, endpointColumn k l i r = 0 := by
    intro r
    dsimp [I,indexAP]
    rw [Finset.sum_image (indexAP_injective (a:=a) hh).injOn]
    exact hsum r
  obtain ⟨z,hz⟩ := (endpoint_zero_sums_iff_index_product_power k l I hsub h0).mp hsumI
  refine ⟨z,?_⟩
  dsimp [I,indexAP] at hz
  rwa [Finset.prod_image (indexAP_injective (a:=a) hh).injOn] at hz

/-- Balanced endpoint rows of maximum rank contain no zero-sum four-term
index progression, even though every small-prime row sum is zero. -/
theorem endpoint_square_no_four_AP (k a h : ℕ) (hk : 7 ≤ k) (hh : 0 < h)
    (hend : a+3*h < k) :
    ¬ (∀ r : Nat.primesBelow k,
      ∑ j ∈ Finset.range 4, endpointColumn k 2 (a+j*h) r = 0) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases ha : a = 0
  · subst a
    simp only [zero_add]
    apply endpoint_origin_AP_not_zero_sums k 2 4 h (by omega) hh (by omega) (by simpa using hend)
  · intro hsum
    have ha' : 0 < a := Nat.pos_of_ne_zero ha
    obtain ⟨z,hz⟩ := endpoint_positive_AP_zero_sums_give_power k 2 a h 4 ha' hh
      (by omega) (by simpa using hend) hsum
    have hprod : a*(a+h)*(a+2*h)*(a+3*h)=z^2 := by
      simpa [Finset.prod_range_succ] using hz
    exact ConcordantDescent.euler_four_square_product a h z ha' hh hprod

/-- The corresponding maximal-rank profile has no zero-sum three-term
index progression for cubes. -/
theorem endpoint_cubic_no_three_AP (k a h : ℕ) (hk : 5 ≤ k) (hh : 0 < h)
    (hend : a+2*h < k) :
    ¬ (∀ r : Nat.primesBelow k,
      ∑ j ∈ Finset.range 3, endpointColumn k 3 (a+j*h) r = 0) := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_cases ha : a = 0
  · subst a
    simp only [zero_add]
    apply endpoint_origin_AP_not_zero_sums k 3 3 h (by omega) hh (by omega) (by simpa using hend)
  · intro hsum
    have ha' : 0 < a := Nat.pos_of_ne_zero ha
    obtain ⟨z,hz⟩ := endpoint_positive_AP_zero_sums_give_power k 3 a h 3 ha' hh
      (by omega) (by simpa using hend) hsum
    have hprod : a*(a+h)*(a+2*h)=z^3 := by
      simpa [Finset.prod_range_succ] using hz
    have hprodq : (a:ℚ)*((a:ℚ)+(h:ℚ))*((a:ℚ)+2*(h:ℚ))=(z:ℚ)^3 := by
      exact_mod_cast hprod
    have hA : 0 < (a:ℚ) := by exact_mod_cast ha'
    have hH : 0 < (h:ℚ) := by exact_mod_cast hh
    apply Erdos672CubicDescent.positive_rational_AP_product_not_cube
      (a:ℚ) ((a:ℚ)+(h:ℚ)) ((a:ℚ)+2*(h:ℚ)) (z:ℚ)
      hA (by linarith) (by linarith) (by ring) (by linarith) hprodq

/-- A proposed rank-free shortening principle for the endpoint profiles. -/
def EndpointForcesZeroSum (p m : ℕ) : Prop :=
  ∃ K, ∀ k, K ≤ k → ∃ a h : ℕ, 0 < h ∧ a+(m-1)*h < k ∧
    ∀ r : Nat.primesBelow k, ∑ j ∈ Finset.range m, endpointColumn k p (a+j*h) r = 0

/-- On endpoint profiles, forcing a short zero-sum AP at every large length
is equivalent to an actual primitive perfect-power witness at that short
length. Thus such a forcing principle cannot itself prove its target case. -/
theorem endpoint_forcing_iff_short_witness (p m : ℕ) [Fact p.Prime]
    (hm : 3 ≤ m) (hdiv : p ∣ m) :
    EndpointForcesZeroSum p m ↔ Erdos672Shortening.HasWitness m p := by
  constructor
  · rintro ⟨K,hK⟩
    let k := max K (2*(m-1)+1)
    have hKk : K ≤ k := le_max_left _ _
    have hsize : 2*(m-1) ≤ k-1 := by dsimp [k]; have := le_max_right K (2*(m-1)+1); omega
    obtain ⟨a,h,hh,hend,hsum⟩ := hK k hKk
    have ha : 0 < a := by
      by_contra ha'
      have ha0 : a=0 := by omega
      subst a
      have horig := endpoint_origin_AP_not_zero_sums k p m h hm hh hsize (by simpa using hend)
      apply horig
      simpa using hsum
    obtain ⟨q,hq⟩ := endpoint_positive_AP_zero_sums_give_power k p a h m ha hh
      (by omega) hend hsum
    exact Erdos672Shortening.normalize_multiple_length m p a h q ha hh
      (Fact.out : p.Prime).pos hdiv hq
  · rintro ⟨n,d,q,hn,hd,hcop,hprod⟩
    refine ⟨n+(m-1)*d+1, ?_⟩
    intro k hk
    have hend : n+(m-1)*d < k := by omega
    let I := indexAP n d m
    have hsub : I ⊆ Finset.range k := indexAP_subset (by omega) hend
    have h0 : 0 ∉ I := by
      intro hmem
      dsimp [I,indexAP] at hmem
      rcases Finset.mem_image.mp hmem with ⟨j,hj,heq⟩
      omega
    have hprodI : (∏ i ∈ I, i) = q^p := by
      dsimp [I,indexAP]
      rw [Finset.prod_image (indexAP_injective (a:=n) hd).injOn]
      exact hprod
    have hsumI := (endpoint_zero_sums_iff_index_product_power k p I hsub h0).mpr ⟨q,hprodI⟩
    refine ⟨n,d,hd,hend,?_⟩
    intro r
    have hh := hsumI r
    dsimp [I,indexAP] at hh
    rwa [Finset.sum_image (indexAP_injective (a:=n) hd).injOn] at hh

/-- Equal endpoint columns at positive indices give a rational power ratio. -/
theorem endpoint_equal_positive_columns_ratio (k p A B : ℕ)
    (hp : 0 < p) (hA : 0 < A) (hB : 0 < B) (hAk : A < k) (hBk : B < k)
    (heq : ∀ r : Nat.primesBelow k, endpointColumn k p A r = endpointColumn k p B r) :
    ∃ x : ℚ, (A:ℚ)=(B:ℚ)*x^p := by
  apply Erdos672Classes.rational_ratio_power_of_equal_valuations hp hA.ne' hB.ne'
  intro r hr
  by_cases hrk : r < k
  · have hh := heq ⟨r, Nat.mem_primesBelow.mpr ⟨hrk,hr⟩⟩
    simpa [endpointColumn, Erdos672PrimeRows.distanceRow, hA.ne', hB.ne',
      Nat.dist_zero_right] using hh
  · have hAr : A < r := by omega
    have hBr : B < r := by omega
    have hvA := padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hA hAr)
    have hvB := padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hB hBr)
    simp [hvA,hvB]

/-- Any nonconstant monochromatic positive-index triple would give a
progression of three rational pth powers. The no-three input is explicit;
Darmon--Merel supplies it externally for odd primes at least five. -/
theorem endpoint_no_monochromatic_three_of_no_three
    (k p a h : ℕ) [Fact p.Prime] (hno : Erdos672Classes.NoThreeRationalPowers p)
    (hh : 0 < h) (hend : a+2*h < k) :
    ¬ (∀ j < 3, ∀ r : Nat.primesBelow k,
      endpointColumn k p (a+j*h) r = endpointColumn k p a r) := by
  intro hmono
  by_cases ha : a=0
  · subst a
    have hk2 : 2 < k := by nlinarith [hh,hend]
    let r : Nat.primesBelow k := ⟨2, Nat.mem_primesBelow.mpr ⟨hk2,Nat.prime_two⟩⟩
    have h1 := hmono 1 (by omega) r
    have h2 := hmono 2 (by omega) r
    have hc : endpointColumn k p h r = endpointColumn k p (2*h) r := by
      simpa using h1.trans h2.symm
    have h2h : 2*h ≠ 0 := by nlinarith
    have hv : padicValNat 2 (2*h) = 1+padicValNat 2 h := by
      letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [padicValNat.mul (by norm_num) hh.ne', padicValNat_self]
    have hc' : (padicValNat 2 h : ZMod p) = (padicValNat 2 (2*h) : ZMod p) := by
      simpa [r, endpointColumn, Erdos672PrimeRows.distanceRow, Nat.dist_zero_right,
        hh.ne',h2h] using hc
    rw [hv, Nat.cast_add, Nat.cast_one] at hc'
    have hone : (1 : ZMod p) = 0 := by
      linear_combination -hc'
    exact one_ne_zero hone
  · have ha' : 0 < a := Nat.pos_of_ne_zero ha
    have ha1 : 0 < a+h := by omega
    have ha2 : 0 < a+2*h := by omega
    have hclass1 : ∀ r : Nat.primesBelow k,
        endpointColumn k p (a+h) r = endpointColumn k p a r := by
      intro r
      simpa using hmono 1 (by omega) r
    have hclass2 : ∀ r : Nat.primesBelow k,
        endpointColumn k p (a+2*h) r = endpointColumn k p a r := by
      intro r
      simpa using hmono 2 (by omega) r
    obtain ⟨x1,hx1⟩ := endpoint_equal_positive_columns_ratio k p (a+h) a
      (Fact.out : p.Prime).pos ha1 ha' (by omega) (by omega) hclass1
    obtain ⟨x2,hx2⟩ := endpoint_equal_positive_columns_ratio k p (a+2*h) a
      (Fact.out : p.Prime).pos ha2 ha' (by omega) (by omega) hclass2
    have hA : 0 < (a:ℚ) := by exact_mod_cast ha'
    have hH : 0 < (h:ℚ) := by exact_mod_cast hh
    have hx1' : (a:ℚ)+(h:ℚ)=(a:ℚ)*x1^p := by simpa using hx1
    have hx2' : (a:ℚ)+2*(h:ℚ)=(a:ℚ)*x2^p := by simpa using hx2
    have hxlt : (1:ℚ)^p < x1^p := by
      have hmul : (a:ℚ)*(1:ℚ)^p < (a:ℚ)*x1^p := by
        simp only [one_pow,mul_one]
        linarith
      exact lt_of_mul_lt_mul_left hmul hA.le
    have hapmul : (a:ℚ)*((1:ℚ)^p+x2^p)=(a:ℚ)*(2*x1^p) := by
      simp only [one_pow]
      nlinarith [hx1',hx2']
    have hap := mul_left_cancel₀ hA.ne' hapmul
    exact hno 1 x1 x2 (by simp) hxlt hap

/-- On any selected progression, the concrete AP and the endpoint model
have exactly the same small-prime sums. -/
theorem factorial_selected_row_sums_iff (k l a h m : ℕ) (hk : 0 < k)
    (hl : 2 ≤ l) (hm : 0 < m) (hend : a+(m-1)*h < k) :
    (∀ r : Nat.primesBelow k,
      ∑ j ∈ Finset.range m, (padicValNat r.val (factorialStart k l+(a+j*h)) : ZMod l) = 0) ↔
    (∀ r : Nat.primesBelow k,
      ∑ j ∈ Finset.range m, endpointColumn k l (a+j*h) r = 0) := by
  have heq (r : Nat.primesBelow k) :
      (∑ j ∈ Finset.range m, (padicValNat r.val (factorialStart k l+(a+j*h)) : ZMod l)) =
      ∑ j ∈ Finset.range m, endpointColumn k l (a+j*h) r := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ m-1 := by have := Finset.mem_range.mp hj; omega
    have hmulle := Nat.mul_le_mul_right h hjle
    have hjk : a+j*h < k := by omega
    exact factorial_start_matches k l (a+j*h) hk hl hjk r
  constructor <;> intro hs r
  · rw [← heq r]
    exact hs r
  · rw [heq r]
    exact hs r

/-- This explicit primitive AP has balanced rows but no four-term zero-sum
index progression for squares. -/
theorem factorial_start_square_no_four_AP (k a h : ℕ) (hk : 7 ≤ k)
    (hh : 0 < h) (hend : a+3*h < k) :
    ¬ (∀ r : Nat.primesBelow k,
      ∑ j ∈ Finset.range 4, (padicValNat r.val (factorialStart k 2+(a+j*h)) : ZMod 2) = 0) := by
  intro hsum
  apply endpoint_square_no_four_AP k a h hk hh hend
  exact (factorial_selected_row_sums_iff k 2 a h 4 (by omega) (by omega)
    (by omega) (by simpa using hend)).mp hsum

/-- The analogous explicit primitive AP has no three-term zero-sum index
progression for cubes. -/
theorem factorial_start_cubic_no_three_AP (k a h : ℕ) (hk : 5 ≤ k)
    (hh : 0 < h) (hend : a+2*h < k) :
    ¬ (∀ r : Nat.primesBelow k,
      ∑ j ∈ Finset.range 3, (padicValNat r.val (factorialStart k 3+(a+j*h)) : ZMod 3) = 0) := by
  intro hsum
  apply endpoint_cubic_no_three_AP k a h hk hh hend
  exact (factorial_selected_row_sums_iff k 3 a h 3 (by omega) (by omega)
    (by omega) (by simpa using hend)).mp hsum

/-- The same forcing question for the concrete factorial-start AP. -/
def FactorialForcesZeroSum (p m : ℕ) : Prop :=
  ∃ K, ∀ k, K ≤ k → ∃ a h : ℕ, 0 < h ∧ a+(m-1)*h < k ∧
    ∀ r : Nat.primesBelow k,
      ∑ j ∈ Finset.range m,
        (padicValNat r.val (factorialStart k p+(a+j*h)) : ZMod p) = 0

/-- The exact obstruction holds already for actual positive coprime APs:
forcing a short zero-sum subprogression in all the factorial examples is
equivalent to a genuine primitive witness at that short length. -/
theorem factorial_forcing_iff_short_witness (p m : ℕ) [Fact p.Prime]
    (hm : 3 ≤ m) (hdiv : p ∣ m) :
    FactorialForcesZeroSum p m ↔ Erdos672Shortening.HasWitness m p := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [← endpoint_forcing_iff_short_witness p m hm hdiv]
  constructor
  · rintro ⟨K,hK⟩
    refine ⟨max K 1, ?_⟩
    intro k hk
    have hkK : K ≤ k := (le_max_left K 1).trans hk
    have hk0 : 0 < k := by have := (le_max_right K 1).trans hk; omega
    obtain ⟨a,h,hh,hend,hsum⟩ := hK k hkK
    refine ⟨a,h,hh,hend,?_⟩
    exact (factorial_selected_row_sums_iff k p a h m hk0 hp (by omega) hend).mp hsum
  · rintro ⟨K,hK⟩
    refine ⟨max K 1, ?_⟩
    intro k hk
    have hkK : K ≤ k := (le_max_left K 1).trans hk
    have hk0 : 0 < k := by have := (le_max_right K 1).trans hk; omega
    obtain ⟨a,h,hh,hend,hsum⟩ := hK k hkK
    refine ⟨a,h,hh,hend,?_⟩
    exact (factorial_selected_row_sums_iff k p a h m hk0 hp (by omega) hend).mpr hsum

/-- If a primitive AP is a perfect-power witness and its small rows agree
with the positive endpoint rows, then each positive indexed term is the
index times a rational `p`th power. The large-prime witness condition is
used essentially here. -/
theorem global_ratio_of_endpoint_small_rows
    (k p n d q i : ℕ) (hp : p.Prime) (hn : 0 < n) (hk : 0 < k)
    (hcop : n.Coprime d)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^p)
    (hi : 0 < i) (hik : i < k)
    (hrows : ∀ r : Nat.primesBelow k,
      (padicValNat r.val (n+i*d) : ZMod p) = padicValNat r.val i) :
    ∃ x : ℚ, ((n+i*d : ℕ) : ℚ) = (i:ℚ)*x^p := by
  apply Erdos672Classes.rational_ratio_power_of_equal_valuations hp.pos (by omega) hi.ne'
  intro r hr
  by_cases hrk : r < k
  · exact hrows ⟨r, Nat.mem_primesBelow.mpr ⟨hrk,hr⟩⟩
  · have hlarge := Erdos672PrimeRows.large_prime_row_eq_zero_of_power
      hn hk hcop hr (by omega) hprod i hik
    have hindex : padicValNat r i = 0 := padicValNat.eq_zero_of_not_dvd
      (Nat.not_dvd_of_pos_of_lt hi (by omega))
    simpa [Erdos672PrimeRows.valuationRow,hindex] using hlarge

/-- A square witness is impossible if its small valuations match the
endpoint pattern at just the four indices `12,6,4,3`. -/
theorem endpoint_selected_rows_no_square_witness
    (k n d q : ℕ) (hk : 13 ≤ k) (hn : 0 < n) (hcop : n.Coprime d)
    (hr12 : ∀ r : Nat.primesBelow k,
      (padicValNat r.val (n+12*d) : ZMod 2) = padicValNat r.val 12)
    (hr6 : ∀ r : Nat.primesBelow k,
      (padicValNat r.val (n+6*d) : ZMod 2) = padicValNat r.val 6)
    (hr4 : ∀ r : Nat.primesBelow k,
      (padicValNat r.val (n+4*d) : ZMod 2) = padicValNat r.val 4)
    (hr3 : ∀ r : Nat.primesBelow k,
      (padicValNat r.val (n+3*d) : ZMod 2) = padicValNat r.val 3) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ q^2 := by
  intro hprod
  obtain ⟨x12,h12⟩ := global_ratio_of_endpoint_small_rows k 2 n d q 12
    Nat.prime_two hn (by omega) hcop hprod (by omega) (by omega) hr12
  obtain ⟨x6,h6⟩ := global_ratio_of_endpoint_small_rows k 2 n d q 6
    Nat.prime_two hn (by omega) hcop hprod (by omega) (by omega) hr6
  obtain ⟨x4,h4⟩ := global_ratio_of_endpoint_small_rows k 2 n d q 4
    Nat.prime_two hn (by omega) hcop hprod (by omega) (by omega) hr4
  obtain ⟨x3,h3⟩ := global_ratio_of_endpoint_small_rows k 2 n d q 3
    Nat.prime_two hn (by omega) hcop hprod (by omega) (by omega) hr3
  have h12' : (n:ℚ)+12*(d:ℚ)=12*x12^2 := by simpa using h12
  have h6' : (n:ℚ)+6*(d:ℚ)=6*x6^2 := by simpa using h6
  have h4' : (n:ℚ)+4*(d:ℚ)=4*x4^2 := by simpa using h4
  have h3' : (n:ℚ)+3*(d:ℚ)=3*x3^2 := by simpa using h3
  have hzero := Erdos672Reciprocal.four_reciprocals_force_zero
    (n:ℚ) (d:ℚ) x12 x6 x4 x3 h12' h6' h4' h3'
  have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  exact hnq hzero

/-- In particular, the full positive-index endpoint pattern cannot occur
in a global square witness. -/
theorem endpoint_small_rows_no_square_witness
    (k n d q : ℕ) (hk : 13 ≤ k) (hn : 0 < n) (_hd : 0 < d) (hcop : n.Coprime d)
    (hrows : ∀ i, 0 < i → i < k → ∀ r : Nat.primesBelow k,
      (padicValNat r.val (n+i*d) : ZMod 2) = padicValNat r.val i) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ q^2 :=
  endpoint_selected_rows_no_square_witness k n d q hk hn hcop
    (hrows 12 (by omega) (by omega)) (hrows 6 (by omega) (by omega))
    (hrows 4 (by omega) (by omega)) (hrows 3 (by omega) (by omega))

/-- Three selected endpoint columns already contradict a prime-power
witness, provided no three nonconstant rational `p`th powers are in AP. -/
theorem endpoint_selected_rows_no_witness_of_no_three
    (k p n d q : ℕ) (hp : p.Prime) (hk : 7 ≤ k) (hn : 0 < n) (hd : 0 < d)
    (hcop : n.Coprime d) (hno : Erdos672Classes.NoThreeRationalPowers p)
    (hr6 : ∀ r : Nat.primesBelow k,
      (padicValNat r.val (n+6*d) : ZMod p) = padicValNat r.val 6)
    (hr3 : ∀ r : Nat.primesBelow k,
      (padicValNat r.val (n+3*d) : ZMod p) = padicValNat r.val 3)
    (hr2 : ∀ r : Nat.primesBelow k,
      (padicValNat r.val (n+2*d) : ZMod p) = padicValNat r.val 2) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ q^p := by
  intro hprod
  obtain ⟨x6,h6⟩ := global_ratio_of_endpoint_small_rows k p n d q 6
    hp hn (by omega) hcop hprod (by omega) (by omega) hr6
  obtain ⟨x3,h3⟩ := global_ratio_of_endpoint_small_rows k p n d q 3
    hp hn (by omega) hcop hprod (by omega) (by omega) hr3
  obtain ⟨x2,h2⟩ := global_ratio_of_endpoint_small_rows k p n d q 2
    hp hn (by omega) hcop hprod (by omega) (by omega) hr2
  have h6' : (n:ℚ)+6*(d:ℚ)=6*x6^p := by simpa using h6
  have h3' : (n:ℚ)+3*(d:ℚ)=3*x3^p := by simpa using h3
  have h2' : (n:ℚ)+2*(d:ℚ)=2*x2^p := by simpa using h2
  have hnq : 0 < (n:ℚ) := by exact_mod_cast hn
  have hdq : 0 < (d:ℚ) := by exact_mod_cast hd
  apply hno x6 x3 x2
  · nlinarith [h6']
  · nlinarith [h6',h3']
  · nlinarith [h6',h3',h2']

/-- The corresponding all-exponent statement for the full endpoint pattern,
with the no-three-powers input explicit. -/
theorem endpoint_small_rows_no_witness_of_no_three
    (k p n d q : ℕ) (hp : p.Prime) (hk : 7 ≤ k) (hn : 0 < n) (hd : 0 < d)
    (hcop : n.Coprime d) (hno : Erdos672Classes.NoThreeRationalPowers p)
    (hrows : ∀ i, 0 < i → i < k → ∀ r : Nat.primesBelow k,
      (padicValNat r.val (n+i*d) : ZMod p) = padicValNat r.val i) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ q^p :=
  endpoint_selected_rows_no_witness_of_no_three k p n d q hp hk hn hd hcop hno
    (hrows 6 (by omega) (by omega)) (hrows 3 (by omega) (by omega))
    (hrows 2 (by omega) (by omega))

/-- Three selected endpoint columns already exclude a cube witness, with
no external no-three-powers hypothesis. -/
theorem endpoint_selected_rows_no_cube_witness
    (k n d q : ℕ) (hk : 7 ≤ k) (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hr6 : ∀ r : Nat.primesBelow k,
      (padicValNat r.val (n+6*d) : ZMod 3) = padicValNat r.val 6)
    (hr3 : ∀ r : Nat.primesBelow k,
      (padicValNat r.val (n+3*d) : ZMod 3) = padicValNat r.val 3)
    (hr2 : ∀ r : Nat.primesBelow k,
      (padicValNat r.val (n+2*d) : ZMod 3) = padicValNat r.val 2) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ q^3 :=
  endpoint_selected_rows_no_witness_of_no_three k 3 n d q Nat.prime_three hk hn hd hcop
    Erdos672Classes.noThreeRationalCubes hr6 hr3 hr2

/-- A cube witness cannot have all its small rows centered at the left
endpoint; this has no external no-three-powers hypothesis. -/
theorem endpoint_small_rows_no_cube_witness
    (k n d q : ℕ) (hk : 7 ≤ k) (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hrows : ∀ i, 0 < i → i < k → ∀ r : Nat.primesBelow k,
      (padicValNat r.val (n+i*d) : ZMod 3) = padicValNat r.val i) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ q^3 :=
  endpoint_small_rows_no_witness_of_no_three k 3 n d q Nat.prime_three hk hn hd hcop
    Erdos672Classes.noThreeRationalCubes hrows

/-- The explicit factorial-start progression is not a square witness for
any length at least 13. -/
theorem factorial_start_not_square (k q : ℕ) (hk : 13 ≤ k) :
    (∏ i ∈ Finset.range k, (factorialStart k 2+i)) ≠ q^2 := by
  have hrows : ∀ i, 0 < i → i < k → ∀ r : Nat.primesBelow k,
      (padicValNat r.val (factorialStart k 2+i*1) : ZMod 2) =
        padicValNat r.val i := by
    intro i hi hik r
    simp only [mul_one]
    rw [factorial_start_distance k 2 i (by omega) (by omega) hi hik r]
  have he := endpoint_small_rows_no_square_witness
    k (factorialStart k 2) 1 q hk (factorial_start_pos k 2)
    (by omega) (Nat.coprime_one_right _) hrows
  simpa only [mul_one] using he

/-- The explicit factorial-start progression is not a cube witness for
any length at least 7. -/
theorem factorial_start_not_cube (k q : ℕ) (hk : 7 ≤ k) :
    (∏ i ∈ Finset.range k, (factorialStart k 3+i)) ≠ q^3 := by
  have hrows : ∀ i, 0 < i → i < k → ∀ r : Nat.primesBelow k,
      (padicValNat r.val (factorialStart k 3+i*1) : ZMod 3) =
        padicValNat r.val i := by
    intro i hi hik r
    simp only [mul_one]
    rw [factorial_start_distance k 3 i (by omega) (by omega) hi hik r]
  have he := endpoint_small_rows_no_cube_witness
    k (factorialStart k 3) 1 q hk (factorial_start_pos k 3)
    (by omega) (Nat.coprime_one_right _) hrows
  simpa only [mul_one] using he

/-- Explicit check that the balanced-row AP is not a genuine witness. -/
theorem seven_term_model_is_not_square :
    ¬ ∃ q : ℕ, (∏ i ∈ Finset.range 7, (factorialStart 7 2+i)) = q^2 := by
  have hres : ∀ x : ZMod 49, x^2 ≠ 42 := by decide
  rintro ⟨q,hq⟩
  have hq' := congrArg (fun x : ℕ => (x : ZMod 49)) hq
  push_cast at hq'
  have hq'' : (q : ZMod 49)^2 = 42 := by
    rw [← hq']
    norm_num [factorialStart, Finset.prod_range_succ]
    decide
  exact hres (q : ZMod 49) hq''

#print axioms endpoint_selected_rows_no_square_witness
#print axioms endpoint_selected_rows_no_witness_of_no_three
#print axioms endpoint_selected_rows_no_cube_witness
#print axioms global_ratio_of_endpoint_small_rows
#print axioms endpoint_small_rows_no_square_witness
#print axioms endpoint_small_rows_no_witness_of_no_three
#print axioms endpoint_small_rows_no_cube_witness
#print axioms factorial_start_not_square
#print axioms factorial_start_not_cube
#print axioms factorial_forcing_iff_short_witness
#print axioms factorial_selected_row_sums_iff
#print axioms factorial_start_square_no_four_AP
#print axioms factorial_start_cubic_no_three_AP
#print axioms seven_term_model_is_not_square
#print axioms endpoint_equal_positive_columns_ratio
#print axioms endpoint_no_monochromatic_three_of_no_three
#print axioms endpoint_forcing_iff_short_witness
#print axioms endpoint_positive_AP_zero_sums_give_power
#print axioms endpoint_square_no_four_AP
#print axioms endpoint_cubic_no_three_AP
#print axioms endpoint_origin_AP_not_zero_sums
#print axioms window_factorial_valuation
#print axioms window_row
#print axioms window_prime_forced_in_zero_sum
#print axioms endpoint_zero_sum_with_zero_card
#print axioms endpoint_zero_sums_iff_complement_product_power
#print axioms endpoint_zero_sums_iff_index_product_power
#print axioms factorial_start_distance
#print axioms factorial_start_matches
#print axioms factorial_start_balanced
#print axioms balanced_primitive_rank_unbounded
#print axioms factorial_start_rank
#print axioms endpoint_balanced
#print axioms endpoint_prime_column
#print axioms endpoint_span_top
#print axioms endpoint_full_rank
end Erdos672RowBarrier

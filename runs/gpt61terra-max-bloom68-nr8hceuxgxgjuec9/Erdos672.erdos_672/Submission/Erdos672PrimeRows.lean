import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic

/-!
# Universal prime-valuation rows in a perfect-power AP product

For a positive starting term, a nonempty arithmetic progression, and a prime
not dividing its step, an index with maximal `p`-adic valuation has an exact
(non-modular) distance profile away from that index.  If the product is an
`l`th power, its valuation row over `ZMod l` is consequently the corresponding
boundary-distance row.  If the progression is primitive and `p` divides the
step, the row is zero.

For the key local step, let `e` be the maximum valuation.  The step is a unit
modulo `p^(e+1)`, so `p^(e+1) ≤ k` would produce a term of valuation at least
`e+1`.  Thus `k < p^(e+1)`.  The valuation of any nonzero index distance is
therefore at most `e`.  For an index of valuation below `e`, the ultrametric
identity gives the distance valuation exactly; for a tied maximum, the
ultrametric inequality and the distance bound force it to be `e`.  Finally,
the power-product hypothesis gives sum zero modulo `l`, determining the
center entry.

The result is only a necessary condition for a perfect-power product.  In
particular, the center is allowed to depend on the prime.  No primality or
lower-bound hypothesis on `l`, no restriction `p < k`, and no positivity
hypothesis on the common difference are required.
-/

open scoped BigOperators

namespace Erdos672PrimeRows

/-- The residue modulo `l` of the `p`-adic valuation of the `i`th term. -/
def valuationRow (p n d l : ℕ) (i : ℕ) : ZMod l :=
  (padicValNat p (n + i * d) : ZMod l)

/-- The boundary-distance row centered at `j`, with its center chosen to
make the sum over `0, ..., k-1` vanish.  `Nat.dist i j` is `|i-j|`. -/
def distanceRow (p k l j : ℕ) (i : ℕ) : ZMod l :=
  if i = j then
    -(∑ t ∈ (Finset.range k).erase j, (padicValNat p (Nat.dist t j) : ZMod l))
  else (padicValNat p (Nat.dist i j) : ZMod l)

/-- Some one of the first `m` terms is divisible by `m` if the step is
coprime to `m`. -/
theorem exists_term_divisible_of_coprime_step {n d m : ℕ}
    (hm : 0 < m) (hcop : d.Coprime m) : ∃ i < m, m ∣ n + i * d := by
  let : NeZero m := ⟨hm.ne'⟩
  let x : ZMod m := -(n : ZMod m) * (d : ZMod m)⁻¹
  let i : ℕ := x.val
  have hi : i < m := ZMod.val_lt x
  have hcast : (i : ZMod m) = x := ZMod.natCast_zmod_val x
  have heq : ((n + i * d : ℕ) : ZMod m) = 0 := by
    rw [Nat.cast_add, Nat.cast_mul, hcast]
    dsimp only [x]
    rw [mul_assoc, mul_comm (d : ZMod m)⁻¹, ZMod.coe_mul_inv_eq_one d hcop,
      mul_one, add_neg_cancel]
  exact ⟨i, hi, (ZMod.natCast_eq_zero_iff (n + i * d) m).mp heq⟩

/-- At a maximal valuation `e`, the interval length is strictly below
`p^(e+1)`.  This is true even when the maximum is attained more than once. -/
theorem max_valuation_pow_gt_length {n d k p j : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpnd : ¬p ∣ d)
    (hmax : ∀ i < k, padicValNat p (n + i * d) ≤ padicValNat p (n + j * d)) :
    k < p ^ (padicValNat p (n + j * d) + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let e := padicValNat p (n + j * d)
  by_contra! hbound
  have hmodpos : 0 < p ^ (e + 1) := pow_pos hp.pos _
  have hcop : d.Coprime (p ^ (e + 1)) := hp.coprime_pow_of_not_dvd hpnd
  obtain ⟨i, hi, hdiv⟩ := exists_term_divisible_of_coprime_step (n := n) hmodpos hcop
  have hik : i < k := lt_of_lt_of_le hi hbound
  have hiv : e + 1 ≤ padicValNat p (n + i * d) :=
    (padicValNat_dvd_iff_le (by omega : n + i * d ≠ 0)).mp hdiv
  have himax := hmax i hik
  change padicValNat p (n + i * d) ≤ e at himax
  omega

/-- The natural distance is the absolute value of the integer difference. -/
theorem natAbs_sub_natCast (i j : ℕ) :
    Int.natAbs ((i : ℤ) - (j : ℤ)) = Nat.dist i j := by
  rcases le_total i j with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h, Nat.dist_eq_sub_of_le h]
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h, Nat.dist_eq_sub_of_le_right h]

/-- The valuation of a nonzero difference of AP terms is exactly the
valuation of the distance of their indices when the step is prime to `p`. -/
theorem ap_difference_valuation {n d p i j : ℕ}
    (hp : p.Prime) (hpnd : ¬p ∣ d) (hij : i ≠ j) :
    padicValRat p (((n + i * d : ℕ) : ℚ) - ((n + j * d : ℕ) : ℚ)) =
      (padicValNat p (Nat.dist i j) : ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : d ≠ 0 := by
    intro h
    subst d
    exact hpnd (dvd_zero p)
  have hdiff : ((i : ℤ) - (j : ℤ)) ≠ 0 := by
    intro h
    have h' : (i : ℤ) = (j : ℤ) := sub_eq_zero.mp h
    exact hij (Int.ofNat_inj.mp h')
  have hdiffq : (((i : ℤ) - (j : ℤ) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hdiff
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have heq : (((n + i * d : ℕ) : ℚ) - ((n + j * d : ℕ) : ℚ)) =
      ((((i : ℤ) - (j : ℤ) : ℤ) : ℚ) * (d : ℚ)) := by
    push_cast
    ring
  rw [heq, padicValRat.mul hdiffq hdq, padicValRat.of_int, padicValRat.of_nat]
  simp [padicValInt, natAbs_sub_natCast, padicValNat.eq_zero_of_not_dvd hpnd]

/-- Every maximal-valuation center gives the exact valuation at every other
index; no perfect-power hypothesis is needed.  Tied maxima are allowed. -/
theorem valuation_eq_distance_of_max {n d k p j i : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpnd : ¬p ∣ d) (hj : j < k)
    (hmax : ∀ t < k, padicValNat p (n + t * d) ≤ padicValNat p (n + j * d))
    (hi : i < k) (hij : i ≠ j) :
    padicValNat p (n + i * d) = padicValNat p (Nat.dist i j) := by
  let : Fact p.Prime := ⟨hp⟩
  have hdistpos : 0 < Nat.dist i j := Nat.dist_pos_of_ne hij
  have hdistlt : Nat.dist i j < k := by
    unfold Nat.dist
    omega
  have hpowgt : k < p ^ (padicValNat p (n + j * d) + 1) :=
    max_valuation_pow_gt_length hn hp hpnd hmax
  have hdistval : padicValNat p (Nat.dist i j) ≤ padicValNat p (n + j * d) := by
    by_contra! h
    have hdiv : p ^ (padicValNat p (n + j * d) + 1) ∣ Nat.dist i j :=
      (padicValNat_dvd_iff_le hdistpos.ne').mpr (by omega)
    have hle := Nat.le_of_dvd hdistpos hdiv
    omega
  have hd : d ≠ 0 := by
    intro h
    subst d
    exact hpnd (dvd_zero p)
  have htermsne : n + i * d ≠ n + j * d := by
    intro h
    exact hij (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd) (Nat.add_left_cancel h))
  have hiq : ((n + i * d : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show n + i * d ≠ 0 by omega)
  have hjq : ((n + j * d : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show n + j * d ≠ 0 by omega)
  have hdiffq : ((n + i * d : ℕ) : ℚ) + -((n + j * d : ℕ) : ℚ) ≠ 0 := by
    rw [← sub_eq_add_neg, sub_ne_zero]
    exact_mod_cast htermsne
  have hdiffval : padicValRat p (((n + i * d : ℕ) : ℚ) + -((n + j * d : ℕ) : ℚ)) =
      (padicValNat p (Nat.dist i j) : ℤ) := by
    rw [← sub_eq_add_neg]
    exact ap_difference_valuation hp hpnd hij
  rcases lt_or_eq_of_le (hmax i hi) with hlt | heq
  · have hltq : padicValRat p ((n + i * d : ℕ) : ℚ) <
        padicValRat p (-((n + j * d : ℕ) : ℚ)) := by
      simp only [padicValRat.neg, padicValRat.of_nat]
      exact_mod_cast hlt
    have hv := padicValRat.add_eq_of_lt (p := p) hdiffq hiq (neg_ne_zero.mpr hjq) hltq
    rw [hdiffval, padicValRat.of_nat] at hv
    exact_mod_cast hv.symm
  · have hv := padicValRat.min_le_padicValRat_add (p := p) hdiffq
    rw [hdiffval, padicValRat.neg, padicValRat.of_nat, padicValRat.of_nat] at hv
    rw [heq, min_self] at hv
    have hge : padicValNat p (n + j * d) ≤ padicValNat p (Nat.dist i j) := by
      exact_mod_cast hv
    omega

/-- A perfect-power product forces the total valuation to vanish modulo
its exponent.  This includes the degenerate exponents `0` and `1`. -/
theorem sum_valuationRow_eq_zero_of_power {n d k l q p : ℕ}
    (hn : 0 < n) (hp : p.Prime)
    (hprod : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    (∑ i ∈ Finset.range k, valuationRow p n d l i) = 0 := by
  have hnz : ∀ i ∈ Finset.range k, n + i * d ≠ 0 := by
    intro i _
    omega
  have hv := congrArg (fun x : ℕ => x.factorization p) hprod
  rw [Nat.factorization_prod_apply hnz, Nat.factorization_pow] at hv
  simp only [Finsupp.smul_apply, nsmul_eq_mul, Nat.factorization_def _ hp] at hv
  have hdiv : l ∣ ∑ i ∈ Finset.range k, padicValNat p (n + i * d) :=
    ⟨padicValNat p q, hv⟩
  have hcast : ((∑ i ∈ Finset.range k, padicValNat p (n + i * d) : ℕ) : ZMod l) = 0 :=
    (ZMod.natCast_eq_zero_iff _ l).mpr hdiv
  simpa only [valuationRow, Nat.cast_sum] using hcast

/-- A prime dividing the step of a primitive progression divides no term. -/
theorem valuation_eq_zero_of_prime_dvd_step {n d p : ℕ}
    (hcop : n.Coprime d) (hp : p.Prime) (hpd : p ∣ d) (i : ℕ) :
    padicValNat p (n + i * d) = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  intro hterm
  have hpn : p ∣ n := by
    have h := Nat.dvd_sub hterm (dvd_mul_of_dvd_right hpd i)
    simpa using h
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop hpn hpd)

/-- If `p` is prime to the step and its row has sum zero, *any*
maximal-valuation index is a center.  This local result needs no hypothesis
about the complete product being a perfect power. -/
theorem prime_row_at_max_of_sum_zero {n d k l p j : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpnd : ¬p ∣ d) (hj : j < k)
    (hmax : ∀ i < k, padicValNat p (n + i * d) ≤ padicValNat p (n + j * d))
    (hsum : (∑ i ∈ Finset.range k, valuationRow p n d l i) = 0) :
    ∀ i < k, valuationRow p n d l i = distanceRow p k l j i := by
  have hlocal : ∀ i < k, i ≠ j →
      valuationRow p n d l i = (padicValNat p (Nat.dist i j) : ZMod l) := by
    intro i hi hij
    exact congrArg (fun a : ℕ => (a : ZMod l))
      (valuation_eq_distance_of_max hn hp hpnd hj hmax hi hij)
  have hrest : (∑ i ∈ (Finset.range k).erase j, valuationRow p n d l i) =
      ∑ i ∈ (Finset.range k).erase j, (padicValNat p (Nat.dist i j) : ZMod l) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne := (Finset.mem_erase.mp hi).1
    have hik := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
    exact hlocal i hik hne
  have hcenter : valuationRow p n d l j =
      -(∑ i ∈ (Finset.range k).erase j, (padicValNat p (Nat.dist i j) : ZMod l)) := by
    apply eq_neg_of_add_eq_zero_left
    calc
      valuationRow p n d l j +
          (∑ i ∈ (Finset.range k).erase j, (padicValNat p (Nat.dist i j) : ZMod l)) =
          valuationRow p n d l j + ∑ i ∈ (Finset.range k).erase j, valuationRow p n d l i := by
            rw [hrest]
      _ = ∑ i ∈ Finset.range k, valuationRow p n d l i :=
          Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj)
      _ = 0 := hsum
  intro i hi
  by_cases hij : i = j
  · subst i
    simpa [distanceRow] using hcenter
  · simpa [distanceRow, hij] using hlocal i hi hij

/-- A perfect-power product supplies the zero-sum hypothesis above. -/
theorem prime_row_at_max_of_power {n d k l q p j : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpnd : ¬p ∣ d) (hj : j < k)
    (hmax : ∀ i < k, padicValNat p (n + i * d) ≤ padicValNat p (n + j * d))
    (hprod : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    ∀ i < k, valuationRow p n d l i = distanceRow p k l j i :=
  prime_row_at_max_of_sum_zero hn hp hpnd hj hmax (sum_valuationRow_eq_zero_of_power hn hp hprod)

/-- For a prime not dividing the step, a maximal center exists whenever its
row has sum zero. -/
theorem prime_row_exists_center_of_sum_zero {n d k l p : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hp : p.Prime) (hpnd : ¬p ∣ d)
    (hsum : (∑ i ∈ Finset.range k, valuationRow p n d l i) = 0) :
    ∃ j < k, (∀ i < k, padicValNat p (n + i * d) ≤ padicValNat p (n + j * d)) ∧
      (∀ i < k, valuationRow p n d l i = distanceRow p k l j i) := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range k)
    (fun i => padicValNat p (n + i * d))
    (Finset.nonempty_range_iff.mpr hk.ne')
  have hj' : j < k := Finset.mem_range.mp hj
  have hmax' : ∀ i < k, padicValNat p (n + i * d) ≤ padicValNat p (n + j * d) := by
    intro i hi
    exact hmax i (Finset.mem_range.mpr hi)
  exact ⟨j, hj', hmax', prime_row_at_max_of_sum_zero hn hp hpnd hj' hmax' hsum⟩

/-- A perfect-power product gives a maximal center for each prime not
    dividing the step. -/
theorem prime_row_exists_center_of_power {n d k l q p : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hp : p.Prime) (hpnd : ¬p ∣ d)
    (hprod : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    ∃ j < k, (∀ i < k, padicValNat p (n + i * d) ≤ padicValNat p (n + j * d)) ∧
      (∀ i < k, valuationRow p n d l i = distanceRow p k l j i) :=
  prime_row_exists_center_of_sum_zero hn hk hp hpnd (sum_valuationRow_eq_zero_of_power hn hp hprod)

/-- The local zero-sum hypothesis alone gives the row classification. -/
theorem prime_row_of_sum_zero {n d k l p : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hcop : n.Coprime d) (hp : p.Prime)
    (hsum : (∑ i ∈ Finset.range k, valuationRow p n d l i) = 0) :
    (∀ i < k, valuationRow p n d l i = 0) ∨
      ∃ j < k, ∀ i < k, valuationRow p n d l i = distanceRow p k l j i := by
  by_cases hpd : p ∣ d
  · left
    intro i _
    simp [valuationRow, valuation_eq_zero_of_prime_dvd_step hcop hp hpd i]
  · right
    obtain ⟨j, hj, _, hrow⟩ := prime_row_exists_center_of_sum_zero hn hk hp hpd hsum
    exact ⟨j, hj, hrow⟩

/-- **Universal prime-row necessary condition.** For a primitive progression
whose product is an `l`th power, every prime-valuation row is zero or a
boundary-distance row.  This holds for every prime, not just primes below
`k`, and for all natural exponents `l`. -/
theorem prime_row_of_power {n d k l q p : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hcop : n.Coprime d) (hp : p.Prime)
    (hprod : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    (∀ i < k, valuationRow p n d l i = 0) ∨
      ∃ j < k, ∀ i < k, valuationRow p n d l i = distanceRow p k l j i :=
  prime_row_of_sum_zero hn hk hcop hp (sum_valuationRow_eq_zero_of_power hn hp hprod)

/-- When `p ≥ k`, every entry of a distance row is zero.  This is an
arithmetic fact even if `p` is not prime. -/
theorem distanceRow_eq_zero_of_ge_length {p k l j i : ℕ}
    (hkp : k ≤ p) (hj : j < k) (hi : i < k) : distanceRow p k l j i = 0 := by
  have hdistzero : ∀ t < k, t ≠ j → padicValNat p (Nat.dist t j) = 0 := by
    intro t ht htj
    apply padicValNat.eq_zero_of_not_dvd
    apply Nat.not_dvd_of_pos_of_lt (Nat.dist_pos_of_ne htj)
    have hlt : Nat.dist t j < k := by
      unfold Nat.dist
      omega
    omega
  have hsum : (∑ t ∈ (Finset.range k).erase j,
      (padicValNat p (Nat.dist t j) : ZMod l)) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have htj := (Finset.mem_erase.mp ht).1
    have htk := Finset.mem_range.mp (Finset.mem_erase.mp ht).2
    rw [hdistzero t htk htj]
    simp
  by_cases hij : i = j
  · subst i
    simp [distanceRow, hsum]
  · simp [distanceRow, hij, hdistzero i hi hij]

/-- Primes at least the length have zero rows in a primitive progression
with a perfect-power product. -/
theorem large_prime_row_eq_zero_of_power {n d k l q p : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hcop : n.Coprime d) (hp : p.Prime) (hkp : k ≤ p)
    (hprod : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    ∀ i < k, valuationRow p n d l i = 0 := by
  rcases prime_row_of_power hn hk hcop hp hprod with hzero | ⟨j, hj, hrow⟩
  · exact hzero
  · intro i hi
    exact (hrow i hi).trans (distanceRow_eq_zero_of_ge_length hkp hj hi)

/-- Equivalently, every prime `p ≥ k` occurs in each term to an exponent
divisible by `l`. -/
theorem large_prime_exponent_dvd_of_power {n d k l q p i : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hcop : n.Coprime d) (hp : p.Prime) (hkp : k ≤ p)
    (hprod : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) (hi : i < k) :
    l ∣ padicValNat p (n + i * d) :=
  (ZMod.natCast_eq_zero_iff (padicValNat p (n + i * d)) l).mp
    (large_prime_row_eq_zero_of_power hn hk hcop hp hkp hprod i hi)

/-- Unfolded simultaneous form of `prime_row_of_power`: each prime has its
own possible center, and the center coordinate is the negative sum of all
the other distance valuations in `ZMod l`. -/
theorem prime_valuation_rows_of_power {n d k l q : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hcop : n.Coprime d)
    (hprod : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    ∀ p, p.Prime →
      (∀ i < k, (padicValNat p (n + i * d) : ZMod l) = 0) ∨
      ∃ j < k,
        (∀ i < k, i ≠ j →
          (padicValNat p (n + i * d) : ZMod l) =
            (padicValNat p (Nat.dist i j) : ZMod l)) ∧
        (padicValNat p (n + j * d) : ZMod l) =
          -(∑ i ∈ (Finset.range k).erase j, (padicValNat p (Nat.dist i j) : ZMod l)) := by
  intro p hp
  rcases prime_row_of_power hn hk hcop hp hprod with hzero | ⟨j, hj, hrow⟩
  · exact Or.inl hzero
  · right
    refine ⟨j, hj, ?_, ?_⟩
    · intro i hi hne
      simpa [valuationRow, distanceRow, hne] using hrow i hi
    · simpa [valuationRow, distanceRow] using hrow j hj

/-- Literal remainder form of the requested result.  Here each `r_i` is
`padicValNat p (n+i*d) % l`, an ordinary natural number.  The final equation
uses integer remainder to express the negative of the sum of the other `r_i`.
It follows from the `ZMod` statement whenever `l > 0`. -/
theorem prime_valuation_remainders_of_power {n d k l q : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hl : 0 < l) (hcop : n.Coprime d)
    (hprod : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    ∀ p, p.Prime →
      (∀ i < k, padicValNat p (n + i * d) % l = 0) ∨
      ∃ j < k,
        (∀ i < k, i ≠ j → padicValNat p (n + i * d) % l =
          padicValNat p (Nat.dist i j) % l) ∧
        (((padicValNat p (n + j * d) % l : ℕ) : ℤ) =
          (-(∑ i ∈ (Finset.range k).erase j,
            ((padicValNat p (n + i * d) % l : ℕ) : ℤ))) % (l : ℤ)) := by
  intro p hp
  rcases prime_valuation_rows_of_power hn hk hcop hprod p hp with hzero | ⟨j, hj, hother, hcenter⟩
  · left
    intro i hi
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ l).mp (hzero i hi))
  · right
    refine ⟨j, hj, ?_, ?_⟩
    · intro i hi hne
      exact (ZMod.natCast_eq_natCast_iff _ _ l).mp (hother i hi hne)
    · have hsum : (∑ i ∈ (Finset.range k).erase j,
          (padicValNat p (n + i * d) : ZMod l)) =
          ∑ i ∈ (Finset.range k).erase j, (padicValNat p (Nat.dist i j) : ZMod l) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hother i (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
          (Finset.mem_erase.mp hi).1
      have hcenter_actual : (padicValNat p (n + j * d) : ZMod l) =
          -(∑ i ∈ (Finset.range k).erase j, (padicValNat p (n + i * d) : ZMod l)) := by
        rw [hsum]
        exact hcenter
      have hc : ((((padicValNat p (n + j * d) % l : ℕ) : ℤ)) : ZMod l) =
          ((-(∑ i ∈ (Finset.range k).erase j,
            ((padicValNat p (n + i * d) % l : ℕ) : ℤ)) : ℤ) : ZMod l) := by
        simpa only [Int.cast_neg, Int.cast_sum, Int.cast_natCast, ZMod.natCast_mod] using hcenter_actual
      have hmod := (ZMod.intCast_eq_intCast_iff _ _ l).mp hc
      have hlt : ((((padicValNat p (n + j * d) % l : ℕ) : ℤ))) < (l : ℤ) := by
        exact_mod_cast Nat.mod_lt _ hl
      have hnonneg : 0 ≤ ((((padicValNat p (n + j * d) % l : ℕ) : ℤ))) := by positivity
      change ((((padicValNat p (n + j * d) % l : ℕ) : ℤ)) % (l : ℤ)) = _ at hmod
      rwa [Int.emod_eq_of_lt hnonneg hlt] at hmod

section Examples

/-! These two small regression examples cover the tied-maximum case and a
nonzero row coming from an actual perfect-power product. -/

private theorem v3_3 : padicValNat 3 3 = 1 :=
  padicValNat.self (by norm_num)

private theorem v3_4 : padicValNat 3 4 = 0 :=
  padicValNat.eq_zero_of_not_dvd (by norm_num)

private theorem v3_5 : padicValNat 3 5 = 0 :=
  padicValNat.eq_zero_of_not_dvd (by norm_num)

private theorem v3_6 : padicValNat 3 6 = 1 := by
  let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h2 : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  calc
    padicValNat 3 6 = padicValNat 3 (3 * 2) := by norm_num
    _ = padicValNat 3 3 + padicValNat 3 2 := padicValNat.mul (by norm_num) (by norm_num)
    _ = 1 := by simp [h2]

/-- The maximum of the 3-adic valuations of `3,4,5,6` is attained at both
ends, and both maximal indices yield the row modulo two. -/
example :
    (∀ i < 4, valuationRow 3 3 1 2 i = distanceRow 3 4 2 0 i) ∧
    (∀ i < 4, valuationRow 3 3 1 2 i = distanceRow 3 4 2 3 i) := by
  have hmax0 : ∀ i < 4, padicValNat 3 (3 + i * 1) ≤ padicValNat 3 (3 + 0 * 1) := by
    intro i hi
    interval_cases i <;> norm_num [v3_3, v3_4, v3_5, v3_6]
  have hmax3 : ∀ i < 4, padicValNat 3 (3 + i * 1) ≤ padicValNat 3 (3 + 3 * 1) := by
    intro i hi
    interval_cases i <;> norm_num [v3_3, v3_4, v3_5, v3_6]
  have hsum : (∑ i ∈ Finset.range 4, valuationRow 3 3 1 2 i) = 0 := by
    norm_num [valuationRow, Finset.sum_range_succ, v3_3, v3_4, v3_5, v3_6]
    exact (ZMod.natCast_eq_zero_iff 2 2).mpr (dvd_refl 2)
  constructor
  · exact prime_row_at_max_of_sum_zero (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hmax0 hsum
  · exact prime_row_at_max_of_sum_zero (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hmax3 hsum

private theorem v2_18 : padicValNat 2 18 = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h9 : padicValNat 2 9 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  calc
    padicValNat 2 18 = padicValNat 2 (2 * 9) := by norm_num
    _ = padicValNat 2 2 + padicValNat 2 9 := padicValNat.mul (by norm_num) (by norm_num)
    _ = 1 := by simp [h9]

private theorem v2_25 : padicValNat 2 25 = 0 :=
  padicValNat.eq_zero_of_not_dvd (by norm_num)

private theorem v2_32 : padicValNat 2 32 = 5 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using (padicValNat.prime_pow (p := 2) 5)

/-- `18 * 25 * 32 = 120²` is a primitive example with a nonzero
2-valuation row, centered at the final index. -/
example :
    (∏ i ∈ Finset.range 3, (18 + i * 7)) = 120^2 ∧
    (18 : ℕ).Coprime 7 ∧
    valuationRow 2 18 7 2 0 ≠ 0 ∧
    (∀ i < 3, valuationRow 2 18 7 2 i = distanceRow 2 3 2 2 i) := by
  have hprod : (∏ i ∈ Finset.range 3, (18 + i * 7)) = 120^2 := by
    norm_num [Finset.prod_range_succ]
  have hmax2 : ∀ i < 3, padicValNat 2 (18 + i * 7) ≤ padicValNat 2 (18 + 2 * 7) := by
    intro i hi
    interval_cases i <;> norm_num [v2_18, v2_25, v2_32]
  refine ⟨hprod, ?_, ?_, ?_⟩
  · norm_num [Nat.Coprime]
  · simp [valuationRow, v2_18]
  · exact prime_row_at_max_of_power (by norm_num) Nat.prime_two (by norm_num)
      (by norm_num) hmax2 hprod

end Examples

#print axioms prime_valuation_rows_of_power
#print axioms prime_valuation_remainders_of_power

end Erdos672PrimeRows

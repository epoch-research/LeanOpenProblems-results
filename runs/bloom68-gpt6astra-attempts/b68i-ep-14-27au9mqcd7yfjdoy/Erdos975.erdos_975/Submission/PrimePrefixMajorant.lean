import Submission.DivisorSieveDefs

/-!
# The finite prime-prefix divisor majorant

A sorted list of prime factors is cut immediately before its product exceeds
`N`. All exponents and cutoffs in this argument are natural numbers. Prime
factors retain their multiplicities, including when the cut splits a prime
power; no coprimality hypothesis is used.
-/

open Finset

namespace Erdos975.DivisorSieve

open DivisorReduction DivisorMajorant

/-- Cut a list at the first factor which makes an accumulated product exceed
`N`. No distinctness assumption on the factors is needed. -/
private theorem exists_product_prefix_cut (l : List ℕ) (a N : ℕ)
    (ha : a ≤ N) (hl : N < a * l.prod) :
    ∃ u p v, l = u ++ p :: v ∧ a * u.prod ≤ N ∧ N < (a * u.prod) * p := by
  induction l generalizing a with
  | nil => simp only [List.prod_nil, mul_one] at hl; omega
  | cons p l ih =>
    by_cases hp : N < a * p
    · exact ⟨[], p, l, rfl, by simpa, by simpa⟩
    · have hap : a * p ≤ N := Nat.le_of_not_gt hp
      have hl' : N < (a * p) * l.prod := by
        simpa only [List.prod_cons, mul_assoc] using hl
      obtain ⟨u, q, v, heq, hu, hq⟩ := ih (a * p) hap hl'
      refine ⟨p :: u, q, v, ?_, ?_, ?_⟩
      · simp only [List.cons_append, heq]
      · simpa only [List.prod_cons, mul_assoc] using hu
      · simpa only [List.prod_cons, mul_assoc] using hq

/-- A product bounded by `N^K` cannot have more than `K*s` factors whose
`s`-th powers are all at least `N`. -/
private theorem length_le_of_power_lower_bound (l : List ℕ) (N K s : ℕ)
    (hN : 1 < N) (hl : l.prod ≤ N ^ K) (hs : ∀ p ∈ l, N ≤ p ^ s) :
    l.length ≤ K * s := by
  have hpow : N ^ l.length ≤ l.prod ^ s := by
    clear hl
    induction l with
    | nil => simp
    | cons p l ih =>
      have hp : N ≤ p ^ s := hs p (by simp)
      have ht : ∀ q ∈ l, N ≤ q ^ s := fun q hq => hs q (by simp [hq])
      simpa only [List.length_cons, List.prod_cons, pow_succ, mul_pow,
        mul_comm] using Nat.mul_le_mul hp (ih ht)
  have hle : N ^ l.length ≤ N ^ (K * s) := by
    calc
      N ^ l.length ≤ l.prod ^ s := hpow
      _ ≤ (N ^ K) ^ s := Nat.pow_le_pow_left hl s
      _ = N ^ (K * s) := (pow_mul N K s).symm
  exact (Nat.pow_le_pow_iff_right hN).mp hle

/-- If `a² > N`, at least half of its divisors have fourth power greater
than `N`. This is divisor complementation, with no root operation. -/
theorem card_divisors_le_two_mul_fourth (a N : ℕ) (ha : N < a ^ 2) :
    a.divisors.card ≤ 2 * (a.divisors.filter fun d => N < d ^ 4).card := by
  have hpoint (d : ℕ) (hd : d ∈ a.divisors) :
      (1 : ℕ) ≤ (if N < d ^ 4 then 1 else 0) +
        (if N < (a / d) ^ 4 then 1 else 0) := by
    by_cases hd4 : N < d ^ 4
    · simp [hd4]
    · have hq4 : N < (a / d) ^ 4 := by
        by_contra hq4
        have hdle : d ^ 4 ≤ N := Nat.le_of_not_gt hd4
        have hqle : (a / d) ^ 4 ≤ N := Nat.le_of_not_gt hq4
        have hprod : d * (a / d) = a :=
          Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        have hbad : N ^ 2 < N ^ 2 := by
          calc
            N ^ 2 < (a ^ 2) ^ 2 := Nat.pow_lt_pow_left ha (by decide)
            _ = d ^ 4 * (a / d) ^ 4 := by
              conv_lhs => rw [← hprod]
              ring
            _ ≤ N ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul hdle hqle
        exact (Nat.lt_irrefl _) hbad
      simp [hq4]
  have hsum := Finset.sum_le_sum hpoint
  have hswap :
      (∑ d ∈ a.divisors, if N < (a / d) ^ 4 then (1 : ℕ) else 0) =
        ∑ d ∈ a.divisors, if N < d ^ 4 then (1 : ℕ) else 0 :=
    Nat.sum_div_divisors a (fun d => if N < d ^ 4 then 1 else 0)
  rw [Finset.sum_add_distrib, hswap] at hsum
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_filter,
    two_mul] using hsum

/-- The smooth large-prefix majorant, with smoothness and size expressed
entirely by natural powers. The two factors may have common primes. -/
theorem power_smooth_factor_majorant (a b N r t : ℕ)
    (hb : b ≠ 0) (ha2 : N < a ^ 2) (haN : a ≤ N)
    (hs : ∀ p ∈ a.primeFactors, p ^ r ≤ N)
    (ht : b.primeFactorsList.length ≤ t) :
    (a * b).divisors.card ≤ 2 ^ (t + 1) * smoothCount (a * b) N r := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha2
  have hsub : (a.divisors.filter fun d => N < d ^ 4) ⊆
      (a * b).divisors ∩ smoothModuli N r := by
    intro d hd
    obtain ⟨hd, hd4⟩ := Finset.mem_filter.mp hd
    have hda := Nat.dvd_of_mem_divisors hd
    refine Finset.mem_inter.mpr ⟨Nat.mem_divisors.mpr
      ⟨hda.trans (dvd_mul_right a b), mul_ne_zero ha0 hb⟩,
      (mem_smoothModuli N r d).mpr ⟨Nat.pos_of_mem_divisors hd,
        (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hda).trans haN, hd4, ?_⟩⟩
    intro p hp
    exact hs p (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hda, ha0⟩)
  have hlarge : a.divisors.card ≤ 2 * smoothCount (a * b) N r :=
    (card_divisors_le_two_mul_fourth a N ha2).trans
      (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
  have hrough : b.divisors.card ≤ 2 ^ t :=
    (card_divisors_le_two_pow_length b).trans (Nat.pow_le_pow_right (by decide) ht)
  calc
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := card_divisors_mul_le a b
    _ ≤ (2 * smoothCount (a * b) N r) * 2 ^ t := Nat.mul_le_mul hlarge hrough
    _ = _ := by ring

/-- The complete finite prime-prefix majorant. Outside the explicitly defined
large-smooth-divisor exception, either the short-divisor term suffices, or a
single smoothness band `2 ≤ r < R` suffices. In particular no second-moment or
compression hypothesis is required. -/
theorem prime_prefix_majorant (K N R m : ℕ)
    (hK : 1 ≤ K) (hN : 2 ≤ N) (_hR : 2 ≤ R)
    (hm : 0 < m) (hmK : m ≤ N ^ K)
    (hex : ¬ HasLargeSmoothDivisor m N R) :
    m.divisors.card ≤ 2 ^ (2 * K) * smallCount m N +
      ∑ r ∈ Finset.Ico 2 R, 2 ^ (K * (r + 1) + 1) * smoothCount m N r := by
  suffices halt :
      m.divisors.card ≤ 2 ^ (2 * K) * smallCount m N ∨
      ∃ r ∈ Finset.Ico 2 R,
        m.divisors.card ≤ 2 ^ (K * (r + 1) + 1) * smoothCount m N r by
    rcases halt with hshort | ⟨r, hr, hsmooth⟩
    · exact hshort.trans (Nat.le_add_right _ _)
    · exact hsmooth.trans ((Finset.single_le_sum
          (f := fun r => 2 ^ (K * (r + 1) + 1) * smoothCount m N r)
          (fun _ _ => Nat.zero_le _) hr).trans
        (Nat.le_add_left _ _))
  by_cases hm2 : m ≤ N ^ 2
  · left
    have hpair := pairing_count m N
    rw [middleCount_eq_zero (by simpa only [pow_two] using hm2),
      ArithmeticFunction.sigma_zero_apply, Nat.add_zero] at hpair
    have hsmall : m.divisors.card ≤ 2 * smallCount m N := by omega
    have hcoef : 2 ≤ 2 ^ (2 * K) := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by decide) (by omega)
    exact hsmall.trans (Nat.mul_le_mul_right _ hcoef)
  have hmN : N < m := by nlinarith
  obtain ⟨u, p, v, hlist, hu, hup⟩ :=
    exists_product_prefix_cut m.primeFactorsList 1 N (by omega)
      (by simpa only [one_mul, Nat.prod_primeFactorsList hm.ne'] using hmN)
  let a := u.prod
  let b := (p :: v).prod
  have haN : a ≤ N := by simpa only [one_mul] using hu
  have hcut : N < a * p := by simpa only [one_mul] using hup
  have hab : a * b = m := by
    change u.prod * (p :: v).prod = m
    rw [← List.prod_append, ← hlist]
    exact Nat.prod_primeFactorsList hm.ne'
  have hprimes : ∀ q ∈ u ++ p :: v, q.Prime := by
    intro q hq
    exact Nat.prime_of_mem_primeFactorsList (by rwa [hlist])
  have huprime : ∀ q ∈ u, q.Prime :=
    fun q hq => hprimes q (List.mem_append.mpr (Or.inl hq))
  have hvprime : ∀ q ∈ p :: v, q.Prime :=
    fun q hq => hprimes q (List.mem_append.mpr (Or.inr hq))
  have hsorted : (u ++ p :: v).Pairwise (· ≤ ·) := by
    rw [← hlist]
    exact (Nat.primeFactorsList_sorted m).pairwise
  obtain ⟨husorted, hvsorted, hcross⟩ := List.pairwise_append.mp hsorted
  have hpmin : ∀ q ∈ p :: v, p ≤ q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact le_rfl
    · exact (List.pairwise_cons.mp hvsorted).1 q hq
  have ha0 : 0 < a := List.prod_pos fun q hq => (huprime q hq).pos
  have hb0 : 0 < b := List.prod_pos fun q hq => (hvprime q hq).pos
  have hbK : b ≤ N ^ K := by
    apply le_trans ?_ hmK
    calc
      b = 1 * b := by simp
      _ ≤ a * b := Nat.mul_le_mul_right b ha0
      _ = m := hab
  have hblen : b.primeFactorsList.length = (p :: v).length :=
    (Nat.primeFactorsList_unique (n := b) rfl hvprime).length_eq.symm
  by_cases hp2 : N ≤ p ^ 2
  · left
    have hlen : (p :: v).length ≤ K * 2 :=
      length_le_of_power_lower_bound (p :: v) N K 2 (by omega) hbK
        (fun q hq => hp2.trans (Nat.pow_le_pow_left (hpmin q hq) 2))
    have ht : b.primeFactorsList.length ≤ 2 * K := by rw [hblen]; omega
    simpa only [hab] using short_factor_majorant a b N (2 * K) hb0.ne' haN ht
  right
  have hp2lt : p ^ 2 < N := Nat.lt_of_not_ge hp2
  have hp0 : 0 < p := (hvprime p (by simp)).pos
  have hpa : p ≤ a :=
    Nat.le_of_mul_le_mul_right (by nlinarith [hp2lt, hcut]) hp0
  have ha2 : N < a ^ 2 := hcut.trans_le
    (by simpa only [pow_two] using Nat.mul_le_mul_left a hpa)
  rcases List.eq_nil_or_concat' u with hu0 | ⟨w, q, huq⟩
  · simp [a, hu0] at ha2
    omega
  have hqmem : q ∈ u := by rw [huq]; simp
  have hqprime : q.Prime := huprime q hqmem
  have hqnext : q ≤ p := hcross q hqmem p (by simp)
  have humax : ∀ x ∈ u, x ≤ q := by
    have hwq : (w ++ [q]).Pairwise (· ≤ ·) := by simpa only [huq] using husorted
    intro x hx
    rw [huq] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (List.pairwise_append.mp hwq).2.2 x hx q (by simp)
    · exact le_of_eq (List.mem_singleton.mp hx)
  have hmax : ∀ x ∈ a.primeFactors, x ≤ q := by
    intro x hx
    apply humax x
    exact (Nat.primeFactorsList_unique (n := a) rfl huprime).mem_iff.mpr
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hx)
  have hamem : a ∈ m.divisors := Nat.mem_divisors.mpr
    ⟨by rw [← hab]; exact dvd_mul_right a b, hm.ne'⟩
  have hqR : N < q ^ R := by
    by_contra h
    apply hex
    refine ⟨a, hamem, haN, ha2, ?_⟩
    intro x hx
    exact (Nat.pow_le_pow_left (hmax x hx) R).trans (Nat.le_of_not_gt h)
  let r := Nat.log q N
  have hr2 : 2 ≤ r := Nat.le_log_of_pow_le hqprime.one_lt
    ((Nat.pow_le_pow_left hqnext 2).trans hp2lt.le)
  have hrR : r < R := Nat.log_lt_of_lt_pow (by omega) hqR
  have hqr : q ^ r ≤ N := Nat.pow_log_le_self q (by omega)
  have hqr1 : N < q ^ (r + 1) := Nat.lt_pow_succ_log_self hqprime.one_lt N
  have hlen : (p :: v).length ≤ K * (r + 1) :=
    length_le_of_power_lower_bound (p :: v) N K (r + 1) (by omega) hbK
      (fun x hx => hqr1.le.trans
        (Nat.pow_le_pow_left (hqnext.trans (hpmin x hx)) (r + 1)))
  have ht : b.primeFactorsList.length ≤ K * (r + 1) := by rwa [hblen]
  refine ⟨r, Finset.mem_Ico.mpr ⟨hr2, hrR⟩, ?_⟩
  simpa only [hab] using power_smooth_factor_majorant a b N r (K * (r + 1))
    hb0.ne' ha2 haN (fun x hx => (Nat.pow_le_pow_left (hmax x hx) r).trans hqr) ht

end Erdos975.DivisorSieve

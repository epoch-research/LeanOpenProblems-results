import FormalConjecturesUtil

/-!
# Partial results on consecutive equal totients

This module records rigorously checked restrictions and constructions related to Erdős
Problem 1003. It neither proves nor disproves the unrestricted infinitude question.
A *collision* means `Nat.totient n = Nat.totient (n + 1)`.

The main theorem `power_two_common_value_exact` classifies collisions whose common totient
is a power of two: their indices are exactly `1, 3, 15, 255, 65535, 4294967295`.
This is not a classification of all collisions; for example, `collision_104` has common
value `48`.

The proof first classifies collisions whose successor is a power of two. Their odd member
is squarefree, all its prime factors are Fermat numbers, and a multiplicative-order argument
forces the exponent to be a power of two. The Fermat product identity and the compositeness
of the sixth Fermat number then give the six indices. For the general power-of-two common
value, an Euler-product estimate shows that the odd neighbor's totient is more than half
its value; comparison with the even neighbor forces the latter to be a power of two.

Independently, `fixed_support_finite` proves finiteness when both neighbors' prime-factor
supports lie in a fixed finite set, using `pair_support_injective`. The prime-gate theorem
`prime_gate_step` constructs a larger odd collision from an odd collision when its
particular primality hypothesis holds; it does not supply an infinite sequence of gates.
-/

namespace Erdos1003.Partial

open scoped Nat
open Finset Nat ZMod

/- ## Fermat-family collisions -/

/-- The totient of a product of an initial segment of prime Fermat numbers. -/
theorem totient_fermat_prod_of_prime (k : ℕ)
    (hp : ∀ i < k, (Nat.fermatNumber i).Prime) :
    Nat.totient (∏ i ∈ range k, Nat.fermatNumber i) = 2 ^ (2 ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcop : (∏ i ∈ range k, Nat.fermatNumber i).Coprime (Nat.fermatNumber k) := by
      apply Nat.coprime_prod_left_iff.mpr
      intro i hi
      exact Nat.coprime_fermatNumber_fermatNumber (Nat.ne_of_lt (Finset.mem_range.mp hi))
    have hprev := ih (fun i hi => hp i (Nat.lt_succ_of_lt hi))
    have hkprime := hp k (Nat.lt_succ_self k)
    rw [Finset.prod_range_succ, Nat.totient_mul hcop, Nat.totient_prime hkprime, hprev]
    simp only [Nat.fermatNumber, Nat.add_sub_cancel]
    rw [← pow_add, pow_succ (2 : ℕ) k]
    congr 1
    have hx : 0 < (2 : ℕ)^k := Nat.two_pow_pos k
    omega

/-- Every prime initial Fermat segment gives a consecutive equal-totient pair. -/
theorem fermat_family_collision_of_prime (k : ℕ)
    (hp : ∀ i < k, (Nat.fermatNumber i).Prime) :
    Nat.totient (2 ^ (2 ^ k) - 1) = Nat.totient ((2 ^ (2 ^ k) - 1) + 1) := by
  have hprod : (∏ i ∈ range k, Nat.fermatNumber i) = 2 ^ (2 ^ k) - 1 := by
    rw [Nat.prod_fermatNumber]
    simp only [Nat.fermatNumber]
    omega
  have hphi := totient_fermat_prod_of_prime k hp
  rw [hprod] at hphi
  have hpow : 0 < (2 : ℕ) ^ (2 ^ k) := by positivity
  rw [Nat.sub_add_cancel (by omega : 1 ≤ (2 : ℕ) ^ (2 ^ k)), hphi,
    Nat.totient_prime_pow Nat.prime_two (by positivity : 0 < (2 : ℕ) ^ k)]
  simp

/-- The sixth Fermat number is composite. -/
theorem fermat_five_not_prime : ¬ (Nat.fermatNumber 5).Prime := by norm_num [Nat.fermatNumber]

/-- The fifth initial Fermat segment gives the largest power-of-two collision. -/
theorem fermat_five_collision : Nat.totient 4294967295 = Nat.totient (4294967295 + 1) := by
  have h := fermat_family_collision_of_prime 5 (by
    intro i hi
    interval_cases i <;> norm_num [Nat.fermatNumber])
  norm_num at h ⊢
  exact h

/-- The totient of the Fermat-number product factors without any primality assumption. -/
theorem totient_fermat_prod (k : ℕ) :
    Nat.totient (∏ i ∈ range k, Nat.fermatNumber i) =
      ∏ i ∈ range k, Nat.totient (Nat.fermatNumber i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcop : (∏ i ∈ range k, Nat.fermatNumber i).Coprime (Nat.fermatNumber k) := by
      apply Nat.coprime_prod_left_iff.mpr
      intro i hi
      exact Nat.coprime_fermatNumber_fermatNumber (Nat.ne_of_lt (Finset.mem_range.mp hi))
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Nat.totient_mul hcop, ih]

/-- The shifted Fermat factors multiply to half of the next power of two. -/
theorem fermat_prod_minus (k : ℕ) :
    (∏ i ∈ range k, (Nat.fermatNumber i - 1)) = 2 ^ (2 ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    simp only [Nat.fermatNumber, Nat.add_sub_cancel]
    rw [← pow_add, pow_succ (2 : ℕ) k]
    congr 1
    have hx : 0 < (2 : ℕ)^k := Nat.two_pow_pos k
    omega

/-- Exactly the prime initial Fermat segments yield this candidate family. -/
theorem fermat_family_collision_iff_prime (k : ℕ) :
    (Nat.totient (2 ^ (2 ^ k) - 1) = Nat.totient ((2 ^ (2 ^ k) - 1) + 1)) ↔
      ∀ i < k, (Nat.fermatNumber i).Prime := by
  constructor
  · intro hh i hi
    by_contra hn
    have hpos (j : ℕ) : 0 < Nat.fermatNumber j := by have := Nat.two_lt_fermatNumber j; omega
    have hle (j : ℕ) : Nat.totient (Nat.fermatNumber j) ≤ Nat.fermatNumber j - 1 := by
      have hlt := Nat.totient_lt (Nat.fermatNumber j) (by have := Nat.two_lt_fermatNumber j; omega)
      omega
    have hneq : Nat.totient (Nat.fermatNumber i) ≠ Nat.fermatNumber i - 1 := by
      intro h
      exact hn ((Nat.totient_eq_iff_prime (hpos i)).mp h)
    have hlt : Nat.totient (Nat.fermatNumber i) < Nat.fermatNumber i - 1 := by
      have := hle i
      omega
    have hprodlt : (∏ j ∈ range k, Nat.totient (Nat.fermatNumber j)) <
        ∏ j ∈ range k, (Nat.fermatNumber j - 1) := by
      apply Finset.prod_lt_prod
      · intro j hj
        exact Nat.totient_pos.mpr (hpos j)
      · intro j hj
        exact hle j
      · exact ⟨i, Finset.mem_range.mpr hi, hlt⟩
    have hprod : (∏ j ∈ range k, Nat.fermatNumber j) = 2 ^ (2 ^ k) - 1 := by
      rw [Nat.prod_fermatNumber]
      simp only [Nat.fermatNumber]
      omega
    have hnφ := totient_fermat_prod k
    rw [hprod] at hnφ
    have hpφ : Nat.totient ((2 ^ (2 ^ k) - 1) + 1) =
        ∏ j ∈ range k, (Nat.fermatNumber j - 1) := by
      rw [fermat_prod_minus]
      have hpow : 0 < (2 : ℕ) ^ (2 ^ k) := by positivity
      rw [Nat.sub_add_cancel (by omega : 1 ≤ (2 : ℕ) ^ (2 ^ k)),
        Nat.totient_prime_pow Nat.prime_two (by positivity : 0 < (2 : ℕ) ^ k)]
      simp
    have : (∏ j ∈ range k, Nat.totient (Nat.fermatNumber j)) =
        ∏ j ∈ range k, (Nat.fermatNumber j - 1) := hnφ.symm.trans (hh.trans hpφ)
    exact hprodlt.ne this
  · exact fermat_family_collision_of_prime k

/-- No Fermat-family candidate with index at least six is a collision. -/
theorem fermat_family_no_collision_of_six_le (k : ℕ) (hk : 6 ≤ k) :
    Nat.totient (2 ^ (2 ^ k) - 1) ≠ Nat.totient ((2 ^ (2 ^ k) - 1) + 1) := by
  intro hh
  have h := (fermat_family_collision_iff_prime k).mp hh 5 (by omega)
  exact fermat_five_not_prime h

/-- The common value for the largest power-of-two collision is `2^31`. -/
theorem fermat_five_totient : Nat.totient 4294967295 = 2147483648 := by
  have h := totient_fermat_prod_of_prime 5 (by
    intro i hi
    interval_cases i <;> norm_num [Nat.fermatNumber])
  rw [Nat.prod_fermatNumber] at h
  norm_num [Nat.fermatNumber] at h
  exact h

/-- Complete classification within the double-exponential Fermat family. -/
theorem fermat_family_exact (k : ℕ) :
    (Nat.totient (2 ^ (2 ^ k) - 1) = Nat.totient ((2 ^ (2 ^ k) - 1) + 1)) ↔
      k ≤ 5 := by
  constructor
  · intro h
    by_contra! hk
    exact fermat_family_no_collision_of_six_le k (by omega) h
  · intro hk
    apply fermat_family_collision_of_prime
    intro i hi
    have hi5 : i < 5 := by omega
    interval_cases i <;> norm_num [Nat.fermatNumber]

/- ## Conditional prime-gate construction -/

/-- The totient of a square equals the input times its totient. -/
lemma totient_square (n : ℕ) : Nat.totient (n * n) = n * Nat.totient n := by
  by_cases hn : n = 0
  · simp [hn]
  have hp : 0 < Nat.totient n := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have h := Nat.totient_gcd_mul_totient_mul n n
  simp only [Nat.gcd_self] at h
  nlinarith

/-- Every prime gate transports an odd adjacent equal-totient pair to a larger one. -/
theorem prime_gate (n : ℕ) (hodd : Odd n)
    (hphi : Nat.totient n = Nat.totient (n + 1))
    (hp : Nat.Prime (n + 2)) :
    Nat.totient (n * (n + 2)) = Nat.totient (n * (n + 2) + 1) := by
  have hcop : n.Coprime (n + 2) := Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr hodd)
  have hid : n * (n + 2) + 1 = (n + 1) * (n + 1) := by ring
  rw [Nat.totient_mul hcop, hid, totient_square,
    Nat.totient_prime hp, hphi]
  have : n + 2 - 1 = n + 1 := by omega
  rw [this]
  ring

/-- A successful prime gate gives a strictly larger odd collision, so the step can be iterated
whenever the next required primality hypothesis is available. -/
theorem prime_gate_step (n : ℕ) (hodd : Odd n)
    (hphi : Nat.totient n = Nat.totient (n + 1)) (hp : Nat.Prime (n + 2)) :
    n < n * (n + 2) ∧ Odd (n * (n + 2)) ∧
      Nat.totient (n * (n + 2)) = Nat.totient (n * (n + 2) + 1) := by
  refine ⟨?_, hodd.mul (hodd.add_even even_two), prime_gate n hodd hphi hp⟩
  have hn : 0 < n := by obtain ⟨k, hk⟩ := hodd; omega
  nlinarith

/- ## Finiteness with fixed prime support -/

/-- Positive coprime numbers have equal normalized totients only if both are 1. -/
theorem coprime_equal_phi_ratios {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (heq : a * Nat.totient b = b * Nat.totient a) : a = 1 ∧ b = 1 := by
  have hadv : a ∣ Nat.totient a := hc.dvd_of_dvd_mul_left (by
    rw [← heq]
    exact dvd_mul_right a (Nat.totient b))
  have hbdv : b ∣ Nat.totient b := hc.symm.dvd_of_dvd_mul_left (by
    rw [heq]
    exact dvd_mul_right b (Nat.totient a))
  have hale := Nat.le_of_dvd (Nat.totient_pos.mpr ha) hadv
  have hble := Nat.le_of_dvd (Nat.totient_pos.mpr hb) hbdv
  constructor
  · by_contra han
    have hlt := Nat.totient_lt a (by omega : 1 < a)
    omega
  · by_contra hbn
    have hlt := Nat.totient_lt b (by omega : 1 < b)
    omega

/-- A collision is uniquely determined by the two prime-factor supports. -/
theorem pair_support_injective {n m : ℕ}
    (hfirst : n.primeFactors = m.primeFactors)
    (hsecond : (n + 1).primeFactors = (m + 1).primeFactors)
    (hn : Nat.totient n = Nat.totient (n + 1))
    (hm : Nat.totient m = Nat.totient (m + 1)) : n = m := by
  let C : ℚ := ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹)
  let D : ℚ := ∏ p ∈ (n + 1).primeFactors, (1 - (p : ℚ)⁻¹)
  have hnC : (Nat.totient n : ℚ) = (n : ℚ) * C := by
    simpa [C] using Nat.totient_eq_mul_prod_factors n
  have hnD : (Nat.totient (n + 1) : ℚ) = ((n : ℚ) + 1) * D := by
    simpa [D] using Nat.totient_eq_mul_prod_factors (n + 1)
  have hmC : (Nat.totient m : ℚ) = (m : ℚ) * C := by
    simpa [C, ← hfirst] using Nat.totient_eq_mul_prod_factors m
  have hmD : (Nat.totient (m + 1) : ℚ) = ((m : ℚ) + 1) * D := by
    simpa [D, ← hsecond] using Nat.totient_eq_mul_prod_factors (m + 1)
  have hleft : (n : ℚ) * C = ((n : ℚ) + 1) * D := by
    rw [← hnC, ← hnD]
    exact_mod_cast hn
  have hright : (m : ℚ) * C = ((m : ℚ) + 1) * D := by
    rw [← hmC, ← hmD]
    exact_mod_cast hm
  have hdpos : 0 < D := by
    have hφpos : (0 : ℚ) < Nat.totient (n + 1) := by
      exact_mod_cast Nat.totient_pos.mpr (show 0 < n + 1 by omega)
    rw [hnD] at hφpos
    by_contra! hdn
    have hnonpos : ((n : ℚ) + 1) * D ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hdn
    linarith
  have hcdpos : 0 < C - D := by
    have hcdeq : (n : ℚ) * (C - D) = D := by nlinarith [hleft]
    by_contra! hcd
    have hnonpos : (n : ℚ) * (C - D) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hcd
    linarith
  have hdiff : ((n : ℚ) - (m : ℚ)) * (C - D) = 0 := by nlinarith [hleft, hright]
  have hnq : (n : ℚ) = (m : ℚ) := by
    have hzero : (n : ℚ) - (m : ℚ) = 0 := (mul_eq_zero.mp hdiff).resolve_right (ne_of_gt hcdpos)
    linarith
  exact_mod_cast hnq

/-- For a fixed finite set of prime factors, there are only finitely many collisions. -/
theorem fixed_support_finite (S : Finset ℕ) :
    Set.Finite {n : ℕ | Nat.totient n = Nat.totient (n + 1) ∧
      n.primeFactors ⊆ S ∧ (n + 1).primeFactors ⊆ S} := by
  let f : ℕ → Finset ℕ × Finset ℕ := fun n => (n.primeFactors, (n + 1).primeFactors)
  apply Set.Finite.of_injOn (f := f) (t := (S.powerset.product S.powerset : Finset (Finset ℕ × Finset ℕ)))
  · intro n hn
    change (n.primeFactors, (n + 1).primeFactors) ∈ S.powerset.product S.powerset
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hn.2.1, Finset.mem_powerset.mpr hn.2.2⟩
  · intro n hn m hm hnm
    apply pair_support_injective ?_ ?_ hn.1 hm.1
    · exact congrArg Prod.fst hnm
    · exact congrArg Prod.snd hnm
  · exact Finset.finite_toSet _

/-- Infinitude would require arbitrarily large prime factors. -/
theorem infinite_implies_unbounded_prime_factors
    (hinf : Set.Infinite {n : ℕ | Nat.totient n = Nat.totient (n + 1)}) (B : ℕ) :
    ∃ n p, Nat.totient n = Nat.totient (n + 1) ∧ B < p ∧
      (p ∈ n.primeFactors ∨ p ∈ (n + 1).primeFactors) := by
  by_contra hex
  apply hinf
  apply (fixed_support_finite (Finset.range (B + 1))).subset
  intro n hn
  refine ⟨hn, ?_, ?_⟩
  · intro p hp
    by_contra hbad
    have hpbig : B < p := by simp only [Finset.mem_range] at hbad; omega
    exact hex ⟨n, p, hn, hpbig, Or.inl hp⟩
  · intro p hp
    by_contra hbad
    have hpbig : B < p := by simp only [Finset.mem_range] at hbad; omega
    exact hex ⟨n, p, hn, hpbig, Or.inr hp⟩

/-- Infinitude is equivalent to the existence of arbitrarily large prime factors. -/
theorem infinite_iff_unbounded_prime_factors :
    Set.Infinite {n : ℕ | Nat.totient n = Nat.totient (n + 1)} ↔
      ∀ B, ∃ n p, Nat.totient n = Nat.totient (n + 1) ∧ B < p ∧
        (p ∈ n.primeFactors ∨ p ∈ (n + 1).primeFactors) := by
  constructor
  · exact infinite_implies_unbounded_prime_factors
  · intro h
    apply Set.infinite_iff_exists_gt.mpr
    intro B
    obtain ⟨n, p, hn, hp, hp_mem⟩ := h (B + 1)
    refine ⟨n, hn, ?_⟩
    rcases hp_mem with h1 | h2
    · obtain ⟨_, hdiv, hnz⟩ := Nat.mem_primeFactors.mp h1
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hdiv
      omega
    · obtain ⟨_, hdiv, _⟩ := Nat.mem_primeFactors.mp h2
      have hle := Nat.le_of_dvd (show 0 < n + 1 by omega) hdiv
      omega

/- ## Other elementary collisions -/

/-- A collision with common value `48`, outside the power-of-two classification. -/
theorem collision_104 : Nat.totient 104 = 48 ∧ Nat.totient 105 = 48 := by decide

/-- The collision at `104` has a common value which is not a power of two. -/
theorem collision_104_not_power_two :
    Nat.totient 104 = Nat.totient (104 + 1) ∧ ¬ ∃ s : ℕ, Nat.totient 104 = 2^s := by
  refine ⟨collision_104.1.trans collision_104.2.symm, ?_⟩
  rintro ⟨s, hs⟩
  have hdiv : 3 ∣ (2 : ℕ)^s := by
    rw [← hs, collision_104.1]
    norm_num
  have h32 : 3 = 2 := Nat.prime_eq_prime_of_dvd_pow (by norm_num) Nat.prime_two hdiv
  norm_num at h32

/-- Three consecutive numbers can have the same totient. -/
theorem triple_collision : φ 5186 = φ 5187 ∧ φ 5187 = φ 5188 := by
  have h1 : φ 5186 = 2592 := by
    rw [show 5186 = 2 * 2593 by norm_num,
      Nat.totient_mul (by norm_num : (2:ℕ).Coprime 2593),
      Nat.totient_two, Nat.totient_prime (by norm_num : Nat.Prime 2593)]
  have h2 : φ 5187 = 2592 := by
    rw [show 5187 = 21 * 247 by norm_num,
      Nat.totient_mul (by norm_num : (21:ℕ).Coprime 247),
      show 21 = 3 * 7 by norm_num,
      show 247 = 13 * 19 by norm_num,
      Nat.totient_mul (by norm_num : (3:ℕ).Coprime 7),
      Nat.totient_mul (by norm_num : (13:ℕ).Coprime 19),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 7),
      Nat.totient_prime (by norm_num : Nat.Prime 13),
      Nat.totient_prime (by norm_num : Nat.Prime 19)]
  have h3 : φ 5188 = 2592 := by
    rw [show 5188 = 4 * 1297 by norm_num,
      Nat.totient_mul (by norm_num : (4:ℕ).Coprime 1297),
      Nat.totient_prime (by norm_num : Nat.Prime 1297)]
    have h4 : φ 4 = 2 := by decide
    norm_num [h4]
  exact ⟨h1.trans h2.symm, h2.trans h3.symm⟩

/-- If a collision has prime successor, its index is `1`. -/
theorem solution_with_prime_successor {n : ℕ} (h : φ n = φ (n+1))
    (hp : (n+1).Prime) : n = 1 := by
  have hn : 0 < n := by have := hp.two_le; omega
  have hphi : φ n = n := by
    rw [h, Nat.totient_prime hp]
    omega
  by_contra hn1
  have hgt : 1 < n := by omega
  have hlt := Nat.totient_lt n hgt
  omega

/- ## Power-of-two successors -/

/-- The residue of 2 has exactly the indicated order, even without primality. -/
theorem order_two_mod_fermat (i : ℕ) :
    orderOf (2 : ZMod (Nat.fermatNumber i)) = 2^(i+1) := by
  have : Fact (2 < Nat.fermatNumber i) := ⟨Nat.two_lt_fermatNumber i⟩
  have hm : (2 : ZMod (Nat.fermatNumber i))^(2^i) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    have hd : Nat.fermatNumber i ∣ (2 : ℕ)^(2^i) + 1 := by simp [Nat.fermatNumber]
    exact_mod_cast (ZMod.natCast_eq_zero_iff ((2 : ℕ)^(2^i) + 1) (Nat.fermatNumber i)).mpr hd
  apply orderOf_eq_prime_pow
  · rw [hm]
    exact neg_one_ne_one
  · rw [pow_succ, pow_mul, hm, neg_one_sq]

/-- Prime divisors of an odd number with power-of-two totient are Fermat numbers. -/
theorem fermat_factor_of_totient_power_two {n p k : ℕ} (hnodd : Odd n)
    (hp : Nat.Prime p) (hpn : p ∣ n) (ht : Nat.totient n = 2^k) :
    ∃ i, p = Nat.fermatNumber i := by
  have hp2 : p ≠ 2 := by
    intro h
    have : 2 ∣ n := by simpa [h] using hpn
    exact hnodd.not_two_dvd_nat this
  have hpm1dvd : p - 1 ∣ 2^k := by
    have hh := Nat.totient_dvd_of_dvd hpn
    rw [Nat.totient_prime hp, ht] at hh
    exact hh
  obtain ⟨e, he, hpe⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hpm1dvd
  have he0 : e ≠ 0 := by
    intro hz
    subst e
    simp only [pow_zero] at hpe
    have := hp.two_le
    omega
  have hpeq : p = 2^e + 1 := by
    have := hp.two_le
    omega
  have hprime : Nat.Prime ((2 : ℕ)^e + 1) := by simpa [← hpeq] using hp
  obtain ⟨i, hi⟩ := Nat.pow_of_pow_add_prime (by norm_num : 1 < (2 : ℕ)) he0 hprime
  refine ⟨i, ?_⟩
  simpa [Nat.fermatNumber, hi] using hpeq

/-- An odd natural number with 2-power totient is squarefree. -/
theorem squarefree_of_odd_totient_power_two {n k : ℕ} (hnodd : Odd n)
    (ht : Nat.totient n = 2^k) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpsq
  have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hpsq
  have htdiv := Nat.totient_dvd_of_dvd (show p^2 ∣ n by simpa [pow_two] using hpsq)
  rw [Nat.totient_prime_pow hp (by norm_num : 0 < 2), ht] at htdiv
  have htdiv' : p * (p-1) ∣ (2:ℕ)^k := by simpa using htdiv
  have hpdiv : p ∣ (2:ℕ)^k :=
    dvd_trans (dvd_mul_right p (p-1)) htdiv'
  have hpeq : p = 2 := Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two hpdiv
  have : 2 ∣ n := by simpa [hpeq] using hpn
  exact hnodd.not_two_dvd_nat this

/-- Divisibility of a Mersenne number by a Fermat number is detected by the order. -/
theorem fermat_dvd_mersenne_iff {i m : ℕ} :
    Nat.fermatNumber i ∣ (2:ℕ)^m - 1 ↔ 2^(i+1) ∣ m := by
  have hm : (1:ℕ) ≤ 2^m := Nat.one_le_two_pow
  have hcast : (((2:ℕ)^m - 1 : ℕ) : ZMod (Nat.fermatNumber i)) =
      (2 : ZMod (Nat.fermatNumber i))^m - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_pow]
    norm_num
  rw [← ZMod.natCast_eq_zero_iff, hcast, sub_eq_zero,
    ← orderOf_dvd_iff_pow_eq_one, order_two_mod_fermat]

/-- Every positive power-of-two neighbor collision has a power-of-two exponent. -/
theorem power_two_neighbor_exponent (m : ℕ) (hm : 0 < m)
    (h : Nat.totient (2^m - 1) = Nat.totient ((2^m - 1) + 1)) :
    ∃ k : ℕ, m = 2^k := by
  have hm0 : m ≠ 0 := by omega
  have heven : Even ((2:ℕ)^m) := even_two.pow_of_ne_zero hm0
  have hnodd : Odd ((2:ℕ)^m - 1) :=
    Nat.Even.sub_odd Nat.one_le_two_pow heven (by decide)
  have ht : Nat.totient (2^m - 1) = 2^(m-1) := by
    have hh := h
    rw [Nat.sub_add_cancel Nat.one_le_two_pow,
      Nat.totient_prime_pow Nat.prime_two hm] at hh
    simpa using hh
  have hsq := squarefree_of_odd_totient_power_two hnodd ht
  obtain ⟨k, u, huodd, hdecomp⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have hu_pos : 0 < u := by
    obtain ⟨a, ha⟩ := huodd
    omega
  have hsmall : 2^k ≤ m := by
    rw [hdecomp]
    have hp := Nat.two_pow_pos k
    nlinarith
  let N : ℕ := 2^m - 1
  let M : ℕ := 2^(2^k) - 1
  have hMpos : 0 < M := by
    dsimp [M]
    have : 1 < (2:ℕ)^(2^k) := by
      exact one_lt_pow (by positivity) (by norm_num)
    omega
  have hsubset : N.primeFactors ⊆ M.primeFactors := by
    intro p hp
    obtain ⟨hprime, hdiv, hnne⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨i, hpi⟩ := fermat_factor_of_totient_power_two hnodd hprime hdiv ht
    have hdiv_m : (2:ℕ)^(i+1) ∣ m := by
      apply fermat_dvd_mersenne_iff.mp
      simpa [N, hpi] using hdiv
    have hdiv_k : (2:ℕ)^(i+1) ∣ 2^k := by
      rw [hdecomp] at hdiv_m
      exact ((Nat.coprime_two_left.mpr huodd).pow_left (i+1)).dvd_of_dvd_mul_right hdiv_m
    have hdiv_M : p ∣ M := by
      rw [hpi]
      exact fermat_dvd_mersenne_iff.mpr hdiv_k
    exact Nat.mem_primeFactors.mpr ⟨hprime, hdiv_M, Nat.ne_of_gt hMpos⟩
  have hdiv : N ∣ M := by
    have hh := (Nat.prod_primeFactors_dvd_iff (Nat.ne_of_gt hMpos)).mpr hsubset
    rw [Nat.prod_primeFactors_of_squarefree hsq] at hh
    exact hh
  have hleNM : N ≤ M := Nat.le_of_dvd hMpos hdiv
  have hlepow : (2:ℕ)^m ≤ 2^(2^k) := by
    dsimp [N, M] at hleNM
    have hm_le : (1:ℕ) ≤ 2^m := Nat.one_le_two_pow
    have hk_le : (1:ℕ) ≤ 2^(2^k) := Nat.one_le_two_pow
    omega
  have hleexp : m ≤ 2^k := (Nat.pow_le_pow_iff_right (by norm_num : 1 < (2:ℕ))).mp hlepow
  exact ⟨k, le_antisymm hleexp hsmall⟩

/-- Complete classification when the successor is any positive power of two. -/
theorem power_two_neighbor_exact (m : ℕ) (hm : 0 < m) :
    (Nat.totient (2^m - 1) = Nat.totient ((2^m - 1) + 1)) ↔
      (m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 ∨ m = 16 ∨ m = 32) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := power_two_neighbor_exponent m hm h
    have hk5 : k ≤ 5 := (fermat_family_exact k).mp (by simpa [hk] using h)
    interval_cases k <;> norm_num at hk <;> omega
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · simpa using (fermat_family_exact 1).mpr (by omega)
    · simpa using (fermat_family_exact 2).mpr (by omega)
    · simpa using (fermat_family_exact 3).mpr (by omega)
    · simpa using (fermat_family_exact 4).mpr (by omega)
    · simpa using (fermat_family_exact 5).mpr (by omega)

/-- Exactly six equal-totient neighbors have a power of two as successor. -/
theorem power_two_successor_exact (n : ℕ) :
    (Nat.totient n = Nat.totient (n + 1) ∧ ∃ m : ℕ, n + 1 = 2^m) ↔
      (n = 1 ∨ n = 3 ∨ n = 15 ∨ n = 255 ∨ n = 65535 ∨ n = 4294967295) := by
  constructor
  · rintro ⟨heq, m, hpow⟩
    have hm0 : m ≠ 0 := by
      intro hm
      subst m
      norm_num at hpow
      have hn0 : n = 0 := by omega
      subst n
      norm_num at heq
    have hmpos : 0 < m := by omega
    have hn : n = 2^m - 1 := by omega
    have hc := (power_two_neighbor_exact m hmpos).mp (by simpa [hn] using heq)
    rcases hc with h1 | h2 | h4 | h8 | h16 | h32
    · subst m; norm_num at hn; omega
    · subst m; norm_num at hn; omega
    · subst m; norm_num at hn; omega
    · subst m; norm_num at hn; omega
    · subst m; norm_num at hn; omega
    · subst m; norm_num at hn; omega
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · constructor
      · decide
      · exact ⟨1, by norm_num⟩
    · constructor
      · simpa using (power_two_neighbor_exact 2 (by omega)).mpr (by omega)
      · exact ⟨2, by norm_num⟩
    · constructor
      · simpa using (power_two_neighbor_exact 4 (by omega)).mpr (by omega)
      · exact ⟨4, by norm_num⟩
    · constructor
      · simpa using (power_two_neighbor_exact 8 (by omega)).mpr (by omega)
      · exact ⟨8, by norm_num⟩
    · constructor
      · simpa using (power_two_neighbor_exact 16 (by omega)).mpr (by omega)
      · exact ⟨16, by norm_num⟩
    · constructor
      · simpa using (power_two_neighbor_exact 32 (by omega)).mpr (by omega)
      · exact ⟨32, by norm_num⟩

/- ## Divisibility of common totients -/

/-- If `e` is even then the totient of `e` is at most `e/2`. -/
theorem even_totient_le_half {e : ℕ} (he : Even e) : 2 * Nat.totient e ≤ e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    obtain ⟨u, rfl⟩ := even_iff_two_dvd.mp he
    by_cases hu : u = 0
    · simp [hu]
    · rcases Nat.even_or_odd u with hEven | hOdd
      · rw [Nat.totient_two_mul_of_even hEven]
        have hu_lt : u < 2 * u := by omega
        have h := ih u hu_lt hEven
        nlinarith
      · rw [Nat.totient_two_mul_of_odd hOdd]
        have h := Nat.totient_le u
        nlinarith

/-- An odd integer > 1 whose totient is not divisible by 4 is an odd prime power. -/
theorem odd_prime_power_of_phi_not_four {n : ℕ} (hnodd : Odd n)
    (hn : 1 < n) (hnfour : ¬ 4 ∣ Nat.totient n) :
    ∃ p k : ℕ, Nat.Prime p ∧ 2 < p ∧ 0 < k ∧ n = p^k := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hp_ne2 : p ≠ 2 := by
    intro heq
    have : 2 ∣ n := by simpa [heq] using hpn
    exact hnodd.not_two_dvd_nat this
  have hp3 : 2 < p := by have := hp.two_le; omega
  have huniq : ∀ {q : ℕ}, Nat.Prime q → q ∣ n → q = p := by
    intro q hq hqn
    by_contra hneq
    have hq_ne2 : q ≠ 2 := by
      intro heq
      have : 2 ∣ n := by simpa [heq] using hqn
      exact hnodd.not_two_dvd_nat this
    have hq3 : 2 < q := by have := hq.two_le; omega
    have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr (fun h => hneq h.symm)
    have hdvd : p*q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpn hqn
    have h2p : 2 ∣ Nat.totient p := (Nat.totient_even hp3).two_dvd
    have h2q : 2 ∣ Nat.totient q := (Nat.totient_even hq3).two_dvd
    have h4prod : 4 ∣ Nat.totient (p*q) := by
      rw [Nat.totient_mul hcop]
      simpa using mul_dvd_mul h2p h2q
    exact hnfour (dvd_trans h4prod (Nat.totient_dvd_of_dvd hdvd))
  have heq := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : n ≠ 0) huniq
  have hk : 0 < n.primeFactorsList.length := by
    by_contra! hh
    have : n.primeFactorsList.length = 0 := by omega
    rw [this, pow_zero] at heq
    omega
  exact ⟨p, n.primeFactorsList.length, hp, hp3, hk, heq⟩

/-- An odd integer with such a totient has totient at least two-thirds of itself. -/
theorem odd_totient_ge_two_thirds {n : ℕ} (hnodd : Odd n)
    (hn : 1 < n) (hnfour : ¬ 4 ∣ Nat.totient n) :
    2 * n ≤ 3 * Nat.totient n := by
  obtain ⟨p, k, hp, hp3, hk, hpow⟩ :=
    odd_prime_power_of_phi_not_four hnodd hn hnfour
  obtain ⟨t, ht⟩ : ∃ t, k = t + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [hpow, ht, Nat.totient_prime_pow hp (by omega)]
  simp only [Nat.add_sub_cancel]
  have hfac : 2*p ≤ 3*(p-1) := by omega
  calc
    2 * p^(t+1) = p^t * (2*p) := by rw [pow_succ]; ring
    _ ≤ p^t * (3*(p-1)) := Nat.mul_le_mul_left _ hfac
    _ = 3 * (p^t * (p-1)) := by ring

/-- Every consecutive collision after `3` has common totient divisible by 4. -/
theorem four_dvd_of_collision {n : ℕ} (hn : 3 < n)
    (hphi : Nat.totient n = Nat.totient (n + 1)) : 4 ∣ Nat.totient n := by
  by_contra hn4
  rcases Nat.even_or_odd n with hEven | hOdd
  · have hn1four : ¬ 4 ∣ Nat.totient (n + 1) := by simpa [← hphi] using hn4
    have hbig := odd_totient_ge_two_thirds hEven.add_one (by omega) hn1four
    have hsmall := even_totient_le_half hEven
    rw [← hphi] at hbig
    omega
  · have hbig := odd_totient_ge_two_thirds hOdd (by omega) hn4
    have hsmall := even_totient_le_half hOdd.add_one
    rw [← hphi] at hsmall
    omega

/-- The only collision whose common value is 2 modulo 4 is `(3,4)`. -/
theorem collision_phi_two_mod_four (n : ℕ) :
    (Nat.totient n = Nat.totient (n + 1) ∧ Nat.totient n % 4 = 2) ↔ n = 3 := by
  constructor
  · rintro ⟨h, hmod⟩
    have hn4 : ¬ 4 ∣ Nat.totient n := by
      intro hd
      have hzero := Nat.mod_eq_zero_of_dvd hd
      omega
    have hnle : n ≤ 3 := by
      by_contra! hn
      exact hn4 (four_dvd_of_collision hn h)
    interval_cases n
    · norm_num at h
    · norm_num at hmod
    · norm_num at hmod
    · rfl
  · rintro rfl
    decide

/-- In particular, the totient value 2 has exactly three preimages. -/
theorem totient_eq_two_iff (n : ℕ) :
    Nat.totient n = 2 ↔ n = 3 ∨ n = 4 ∨ n = 6 := by
  have odd_aux {m : ℕ} (hodd : Odd m) (hphi : Nat.totient m = 2) : m = 3 := by
    have hm : 1 < m := by
      by_contra! h
      interval_cases m <;> norm_num at hphi
    have hm4 : ¬ 4 ∣ Nat.totient m := by rw [hphi]; norm_num
    have hbound := odd_totient_ge_two_thirds hodd hm hm4
    rw [hphi] at hbound
    have hne2 : m ≠ 2 := by intro h; subst m; norm_num at hodd
    omega
  constructor
  · intro hphi
    rcases Nat.even_or_odd n with heven | hodd
    · obtain ⟨u, rfl⟩ := even_iff_two_dvd.mp heven
      rcases Nat.even_or_odd u with huEven | huOdd
      · rw [Nat.totient_two_mul_of_even huEven] at hphi
        have hphi_one : Nat.totient u = 1 := by omega
        rcases Nat.totient_eq_one_iff.mp hphi_one with h1 | h2
        · subst u; norm_num at huEven
        · subst u; norm_num
      · rw [Nat.totient_two_mul_of_odd huOdd] at hphi
        have : u = 3 := odd_aux huOdd hphi
        subst u; norm_num
    · exact Or.inl (odd_aux hodd hphi)
  · rintro (rfl | rfl | rfl) <;> decide

/-- Exact exceptional set for collisions whose common totient is not divisible by 4. -/
theorem collision_not_four (n : ℕ) :
    (Nat.totient n = Nat.totient (n + 1) ∧ ¬ 4 ∣ Nat.totient n) ↔
      (n = 1 ∨ n = 3) := by
  constructor
  · rintro ⟨h, hn4⟩
    have hnle : n ≤ 3 := by
      by_contra! hn
      exact hn4 (four_dvd_of_collision hn h)
    interval_cases n
    · norm_num at h
    · exact Or.inl rfl
    · have hc : Nat.totient 3 = 2 := by decide
      norm_num [hc] at h
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> decide

/- ## Classification of power-of-two common values -/

/-- The full initial Fermat Euler product is strictly above one-half. -/
theorem fermat_product_gt_half (k : ℕ) :
    (1 / 2 : ℚ) < ∏ i ∈ Finset.range k, (1 - (Nat.fermatNumber i : ℚ)⁻¹) := by
  let A : ℕ := ∏ i ∈ Finset.range k, Nat.fermatNumber i
  let B : ℕ := ∏ i ∈ Finset.range k, (Nat.fermatNumber i - 1)
  have hApos : 0 < A := by
    dsimp [A]
    apply Finset.prod_pos
    intro i hi
    have := Nat.two_lt_fermatNumber i
    omega
  have h2B : A + 1 = 2 * B := by
    dsimp [A, B]
    rw [Nat.prod_fermatNumber, fermat_prod_minus]
    simp only [Nat.fermatNumber]
    have hpow : 0 < (2 : ℕ) ^ k := Nat.two_pow_pos k
    have hid : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel hpow
    calc
      2 ^ (2 ^ k) + 1 - 2 + 1 = 2 ^ (2 ^ k) := by
        have hpow2 : 0 < (2 : ℕ) ^ (2 ^ k) := Nat.two_pow_pos _
        omega
      _ = 2 * 2 ^ (2 ^ k - 1) := by rw [← pow_succ', Nat.succ_eq_add_one, hid]
  have hprod : (∏ i ∈ Finset.range k, (1 - (Nat.fermatNumber i : ℚ)⁻¹)) = (B : ℚ) / A := by
    dsimp [A, B]
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have hf : 2 < Nat.fermatNumber i := Nat.two_lt_fermatNumber i
    have hne : (Nat.fermatNumber i : ℚ) ≠ 0 := by exact_mod_cast (by omega : Nat.fermatNumber i ≠ 0)
    rw [Nat.cast_sub (by omega : 1 ≤ Nat.fermatNumber i)]
    simp only [Nat.cast_one]
    field_simp
  rw [hprod]
  have hAposQ : 0 < (A : ℚ) := by exact_mod_cast hApos
  apply (lt_div_iff₀ hAposQ).mpr
  have h2BQ : (A : ℚ) + 1 = 2 * (B : ℚ) := by exact_mod_cast h2B
  linarith

/-- Any odd integer with power-of-two totient has totient greater than half itself. -/
theorem odd_power_two_totient_gt_half {n s : ℕ} (hnodd : Odd n)
    (ht : Nat.totient n = 2^s) : n < 2 * Nat.totient n := by
  let T : Finset ℕ := (Finset.range (n+1)).image Nat.fermatNumber
  let f : ℕ → ℚ := fun p => 1 - (p : ℚ)⁻¹
  have hsub : n.primeFactors ⊆ T := by
    intro p hp
    obtain ⟨hprime, hdiv, hnne⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨i, hi⟩ := fermat_factor_of_totient_power_two hnodd hprime hdiv ht
    have hip : i ≤ p := by
      rw [hi]
      exact Nat.fermatNumber_strictMono.id_le i
    have hpn : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hnne) hdiv
    change p ∈ (Finset.range (n+1)).image Nat.fermatNumber
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hi.symm⟩
  have hnonneg : ∀ p ∈ T, 0 ≤ f p := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hpos : (0 : ℚ) < (Nat.fermatNumber i : ℚ) := by
      exact_mod_cast (show 0 < Nat.fermatNumber i from by have := Nat.two_lt_fermatNumber i; omega)
    have hone : (1 : ℚ) ≤ (Nat.fermatNumber i : ℚ) := by
      exact_mod_cast (show 1 ≤ Nat.fermatNumber i from by have := Nat.two_lt_fermatNumber i; omega)
    dsimp [f]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hone)
  have hleone : ∀ p ∈ T, p ∉ n.primeFactors → f p ≤ 1 := by
    intro p hp hnot
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hpos : (0 : ℚ) < (Nat.fermatNumber i : ℚ) := by
      exact_mod_cast (show 0 < Nat.fermatNumber i from by have := Nat.two_lt_fermatNumber i; omega)
    dsimp [f]
    linarith [inv_nonneg.mpr (le_of_lt hpos)]
  have hprodle := Finset.prod_le_prod_of_subset_of_le_one (f := f) hsub hnonneg hleone
  have hprodhalf : (1 / 2 : ℚ) < ∏ p ∈ T, f p := by
    dsimp [T, f]
    rw [Finset.prod_image (by exact Nat.fermatNumber_injective.injOn)]
    exact fermat_product_gt_half (n+1)
  have hφ := Nat.totient_eq_mul_prod_factors n
  have hnpos : 0 < n := by obtain ⟨u, hu⟩ := hnodd; omega
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hnpos
  have hratio : (1 / 2 : ℚ) < ∏ p ∈ n.primeFactors, f p := lt_of_lt_of_le hprodhalf hprodle
  have : (n : ℚ) < 2 * (Nat.totient n : ℚ) := by
    dsimp [f] at hratio
    nlinarith
  exact_mod_cast this

/-- The only positive even integers with totient exactly half are powers of two. -/
theorem even_totient_eq_half_power_two {e : ℕ} (hepos : 0 < e) (he : Even e)
    (hphi : 2 * Nat.totient e = e) : ∃ k : ℕ, e = 2^k := by
  obtain ⟨k, u, huodd, heq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : e ≠ 0)
  have hk : 0 < k := by
    by_contra! hk
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, one_mul] at heq
    have : Even u := by rw [← heq]; exact he
    exact huodd.not_two_dvd_nat this.two_dvd
  have hup : 0 < u := by
    rw [heq] at hepos
    have hpow := Nat.two_pow_pos k
    nlinarith
  have hcop : (2^k).Coprime u := (Nat.coprime_two_left.mpr huodd).pow_left k
  have hphiu : Nat.totient u = u := by
    rw [heq, Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two hk] at hphi
    have hexp : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have hpow : 2 * (2:ℕ)^(k-1) = 2^k := by rw [← pow_succ', Nat.succ_eq_add_one, hexp]
    rw [← hpow] at hphi
    have hpowpos := Nat.two_pow_pos (k-1)
    nlinarith
  have hu : u = 1 := by
    by_contra hu1
    have hu2 : 1 < u := by omega
    have hlt := Nat.totient_lt u hu2
    omega
  exact ⟨k, by simpa [hu] using heq⟩

/-- With power-of-two common value, the larger neighbor must itself be a power of two. -/
theorem collision_power_two_value_forces_successor (n s : ℕ)
    (hphi : Nat.totient n = Nat.totient (n+1))
    (hpower : Nat.totient n = 2^s) : ∃ m : ℕ, n+1 = 2^m := by
  have hnpos : 0 < n := by
    apply Nat.totient_pos.mp
    rw [hpower]
    positivity
  rcases Nat.even_or_odd n with heven | hodd
  · have hn1phi : Nat.totient (n+1) = 2^s := by rw [← hphi, hpower]
    have hbig := odd_power_two_totient_gt_half heven.add_one hn1phi
    have hsmall := even_totient_le_half heven
    rw [← hphi] at hbig
    omega
  · have hbig := odd_power_two_totient_gt_half hodd hpower
    have hsmall := even_totient_le_half hodd.add_one
    have heq : 2 * Nat.totient (n+1) = n+1 := by rw [← hphi] at hsmall ⊢; omega
    exact even_totient_eq_half_power_two (by omega) hodd.add_one heq

/-- The complete finite classification when the common totient is a power of two. -/
theorem power_two_common_value_exact (n : ℕ) :
    (Nat.totient n = Nat.totient (n+1) ∧ ∃ s : ℕ, Nat.totient n = 2^s) ↔
      (n = 1 ∨ n = 3 ∨ n = 15 ∨ n = 255 ∨ n = 65535 ∨ n = 4294967295) := by
  constructor
  · rintro ⟨hphi, s, hpow⟩
    exact (power_two_successor_exact n).mp
      ⟨hphi, collision_power_two_value_forces_successor n s hphi hpow⟩
  · intro hn
    obtain ⟨hphi, m, hm⟩ := (power_two_successor_exact n).mpr hn
    refine ⟨hphi, ?_⟩
    have hnpos : 0 < n := by
      rcases hn with h | h | h | h | h | h <;> omega
    have hmpos : 0 < m := by
      by_contra! h
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero] at hm
      omega
    refine ⟨m-1, ?_⟩
    rw [hphi, hm, Nat.totient_prime_pow Nat.prime_two hmpos]
    simp

/- ## Further structural restrictions -/

/-- Exactly one equal-totient collision starts at a prime. -/
theorem collision_prime_left_exact (n : ℕ) :
    (Nat.Prime n ∧ Nat.totient n = Nat.totient (n+1)) ↔ n = 3 := by
  constructor
  · rintro ⟨hp, hphi⟩
    have hp2 : n ≠ 2 := by
      intro h
      subst n
      have h3 : Nat.totient 3 = 2 := by decide
      norm_num [h3] at hphi
    have hodd := hp.odd_of_ne_two hp2
    have hsmall := even_totient_le_half hodd.add_one
    rw [← hphi, Nat.totient_prime hp] at hsmall
    have h2 := hp.two_le
    omega
  · rintro rfl
    decide

/-- An odd integer with at most two distinct prime factors has totient above half itself. -/
theorem odd_few_factors_totient_gt_half {n : ℕ} (hnodd : Odd n)
    (hc : n.primeFactors.card ≤ 2) : n < 2 * Nat.totient n := by
  let f : ℕ → ℚ := fun p => 1 - (p : ℚ)⁻¹
  have hfactor : ∀ p ∈ n.primeFactors,
      (2/3 : ℚ) ≤ f p ∧ (p ≠ 3 → (4/5 : ℚ) ≤ f p) := by
    intro p hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpne2 : p ≠ 2 := by
      intro heq
      have : 2 ∣ n := by simpa [heq] using hdvd
      exact hnodd.not_two_dvd_nat this
    have hpodd : p % 2 = 1 := hprime.eq_two_or_odd.resolve_left hpne2
    have hp3 : 3 ≤ p := by have := hprime.two_le; omega
    have hpQ : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
    have hpQ3 : (3 : ℚ) ≤ p := by exact_mod_cast hp3
    have hinv3 : (p : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ :=
      (inv_le_inv₀ hpQ (by norm_num)).mpr hpQ3
    constructor
    · dsimp [f]
      norm_num at hinv3
      linarith
    · intro hpne3
      have hp5 : 5 ≤ p := by omega
      have hpQ5 : (5 : ℚ) ≤ p := by exact_mod_cast hp5
      have hinv5 : (p : ℚ)⁻¹ ≤ (5 : ℚ)⁻¹ :=
        (inv_le_inv₀ hpQ (by norm_num)).mpr hpQ5
      dsimp [f]
      norm_num at hinv5
      linarith
  have hhalf : (1/2 : ℚ) < ∏ p ∈ n.primeFactors, f p := by
    have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
        n.primeFactors.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hset : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
      rw [hset]
      norm_num
    · obtain ⟨p, hset⟩ := Finset.card_eq_one.mp h1
      have hmem : p ∈ n.primeFactors := by rw [hset]; simp
      have hp := (hfactor p hmem).1
      rw [hset, Finset.prod_singleton]
      linarith
    · obtain ⟨p, q, hpq, hset⟩ := Finset.card_eq_two.mp h2
      have hpmem : p ∈ n.primeFactors := by rw [hset]; simp
      have hqmem : q ∈ n.primeFactors := by rw [hset]; simp
      have hp2 := (hfactor p hpmem).1
      have hq2 := (hfactor q hqmem).1
      have hpqprod : (1/2 : ℚ) < f p * f q := by
        by_cases hp3 : p = 3
        · have hqne3 : q ≠ 3 := by omega
          have hq4 := (hfactor q hqmem).2 hqne3
          have haux : 0 ≤ (f p - 2/3) * (f q - 4/5) :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith
        · have hp4 := (hfactor p hpmem).2 hp3
          have haux : 0 ≤ (f p - 4/5) * (f q - 2/3) :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith
      rw [hset]
      simpa [hpq] using hpqprod
  have hφ := Nat.totient_eq_mul_prod_factors n
  have hnpos : 0 < n := by obtain ⟨u, hu⟩ := hnodd; omega
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hnpos
  have : (n : ℚ) < 2 * (Nat.totient n : ℚ) := by
    dsimp [f] at hhalf
    nlinarith
  exact_mod_cast this

/-- A collision whose odd member has totient above half itself is a Fermat example. -/
theorem collision_high_odd_density (n : ℕ)
    (hphi : Nat.totient n = Nat.totient (n+1))
    (hlarge : (Odd n ∧ n < 2 * Nat.totient n) ∨
      (Even n ∧ n+1 < 2 * Nat.totient (n+1))) :
      (n = 1 ∨ n = 3 ∨ n = 15 ∨ n = 255 ∨ n = 65535 ∨ n = 4294967295) := by
  rcases hlarge with ⟨hodd, hbig⟩ | ⟨heven, hbig⟩
  · have hsmall := even_totient_le_half hodd.add_one
    have heq : 2 * Nat.totient (n+1) = n+1 := by rw [← hphi] at hsmall ⊢; omega
    have hepos : 0 < n+1 := by omega
    have hpow := even_totient_eq_half_power_two hepos hodd.add_one heq
    exact (power_two_successor_exact n).mp ⟨hphi, hpow⟩
  · have hsmall := even_totient_le_half heven
    rw [← hphi] at hbig
    omega

/-- Three explicit prime divisors force at least three distinct prime factors. -/
theorem three_odd_factors {n : ℕ} (hn : n ≠ 0)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h17 : 17 ∣ n) : 3 ≤ n.primeFactors.card := by
  have hsub : ({3, 5, 17} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h3, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h17, hn⟩
  have hc := Finset.card_mono hsub
  have hcard : ({3, 5, 17} : Finset ℕ).card = 3 := by decide
  rw [hcard] at hc
  exact hc

/-- Exactly three collisions have an odd member with at most two prime factors. -/
theorem collision_few_odd_factors_exact (n : ℕ) :
    (Nat.totient n = Nat.totient (n+1) ∧
      ((Odd n ∧ n.primeFactors.card ≤ 2) ∨
       (Even n ∧ (n+1).primeFactors.card ≤ 2))) ↔
      (n = 1 ∨ n = 3 ∨ n = 15) := by
  constructor
  · rintro ⟨hphi, hside⟩
    rcases hside with ⟨hodd, hcard⟩ | ⟨heven, hcard⟩
    · have hbig := odd_few_factors_totient_gt_half hodd hcard
      have hlist := collision_high_odd_density n hphi (Or.inl ⟨hodd, hbig⟩)
      rcases hlist with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · subst n
        have hthree : 3 ≤ (255 : ℕ).primeFactors.card := three_odd_factors
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        omega
      · subst n
        have hthree : 3 ≤ (65535 : ℕ).primeFactors.card := three_odd_factors
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        omega
      · subst n
        have hthree : 3 ≤ (4294967295 : ℕ).primeFactors.card := three_odd_factors
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        omega
    · have hbig := odd_few_factors_totient_gt_half heven.add_one hcard
      have hsmall := even_totient_le_half heven
      rw [← hphi] at hbig
      omega
  · rintro (rfl | rfl | rfl)
    · refine ⟨by decide, Or.inl ⟨by decide, ?_⟩⟩
      simp
    · refine ⟨by decide, Or.inl ⟨by decide, ?_⟩⟩
      rw [(by norm_num : Nat.Prime 3).primeFactors]
      simp
    · refine ⟨by decide, Or.inl ⟨by decide, ?_⟩⟩
      have h15 : (15 : ℕ).primeFactors = ({3, 5} : Finset ℕ) := by
        rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
          (by norm_num : Nat.Prime 3).primeFactors, (by norm_num : Nat.Prime 5).primeFactors]
        ext p
        simp
      rw [h15]
      decide

/-- A positive even number with just one distinct prime factor is a power of two. -/
theorem even_single_factor_is_power_two {e : ℕ} (hepos : 0 < e) (he : Even e)
    (hc : e.primeFactors.card ≤ 1) : ∃ k : ℕ, e = 2^k := by
  have he0 : e ≠ 0 := by omega
  have h2mem : 2 ∈ e.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he.two_dvd, he0⟩
  have hunique : ∀ {p : ℕ}, Nat.Prime p → p ∣ e → p = 2 := by
    intro p hp hpe
    have hpmem : p ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpe, he0⟩
    exact (Finset.card_le_one.mp hc) p hpmem 2 h2mem
  exact ⟨e.primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd he0 hunique⟩

/-- The totient of an even power of two is a power of two. -/
theorem even_power_two_totient {e : ℕ} (he : Even e)
    (hpow : ∃ k : ℕ, e = 2^k) : ∃ s : ℕ, Nat.totient e = 2^s := by
  obtain ⟨k, hk⟩ := hpow
  have hkpos : 0 < k := by
    by_contra! hn
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hk
    rw [hk] at he
    norm_num at he
  refine ⟨k-1, ?_⟩
  rw [hk, Nat.totient_prime_pow Nat.prime_two hkpos]
  simp

/-- Five explicit prime divisors force at least five distinct prime factors. -/
theorem five_factors {n : ℕ} (hn : n ≠ 0)
    (h2 : 2 ∣ n) (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h17 : 17 ∣ n) (h257 : 257 ∣ n) :
    5 ≤ n.primeFactors.card := by
  have hsub : ({2, 3, 5, 17, 257} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h2, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h3, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h17, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h257, hn⟩
  have hc := Finset.card_mono hsub
  have hcard : ({2, 3, 5, 17, 257} : Finset ℕ).card = 5 := by decide
  rw [hcard] at hc
  exact hc

/-- Every collision with at most four distinct prime factors is one of four small examples. -/
theorem collision_four_total_factors_forward {n : ℕ}
    (hphi : Nat.totient n = Nat.totient (n+1))
    (hc : (n*(n+1)).primeFactors.card ≤ 4) :
    (n = 1 ∨ n = 3 ∨ n = 15 ∨ n = 255) := by
  have hnpos : 0 < n := by
    by_contra! h
    have hn0 : n = 0 := by omega
    subst n
    norm_num at hphi
  have hcop : n.Coprime (n+1) := by simp
  have hsum : n.primeFactors.card + (n+1).primeFactors.card ≤ 4 := by
    rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors] at hc
    exact hc
  have hsix : n = 1 ∨ n = 3 ∨ n = 15 ∨ n = 255 ∨ n = 65535 ∨ n = 4294967295 := by
    rcases Nat.even_or_odd n with heven | hodd
    · by_cases hsmall : (n+1).primeFactors.card ≤ 2
      · have h := (collision_few_odd_factors_exact n).mp
          ⟨hphi, Or.inr ⟨heven, hsmall⟩⟩
        rcases h with h | h | h <;> omega
      · have hsingle : n.primeFactors.card ≤ 1 := by omega
        have hpow := even_single_factor_is_power_two hnpos heven hsingle
        have hφpow := even_power_two_totient heven hpow
        exact (power_two_common_value_exact n).mp ⟨hphi, hφpow⟩
    · by_cases hsmall : n.primeFactors.card ≤ 2
      · have h := (collision_few_odd_factors_exact n).mp
          ⟨hphi, Or.inl ⟨hodd, hsmall⟩⟩
        rcases h with h | h | h <;> omega
      · have hsingle : (n+1).primeFactors.card ≤ 1 := by omega
        have hpow := even_single_factor_is_power_two (by omega) hodd.add_one hsingle
        exact (power_two_successor_exact n).mp ⟨hphi, hpow⟩
  have hc' : (n*(n+1)).primeFactors.card ≤ 4 := by
    rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors]
    exact hsum
  rcases hsix with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · subst n
    have h5 : 5 ≤ ((65535 : ℕ)*(65535+1)).primeFactors.card := five_factors
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  · subst n
    have h5 : 5 ≤ ((4294967295 : ℕ)*(4294967295+1)).primeFactors.card := five_factors
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega

/-- Exact classification with at most four distinct prime factors in the product. -/
theorem collision_four_total_factors_exact (n : ℕ) :
    (Nat.totient n = Nat.totient (n+1) ∧ (n*(n+1)).primeFactors.card ≤ 4) ↔
    (n = 1 ∨ n = 3 ∨ n = 15 ∨ n = 255) := by
  constructor
  · rintro ⟨hphi, hc⟩
    exact collision_four_total_factors_forward hphi hc
  · intro hn
    have hsix : n = 1 ∨ n = 3 ∨ n = 15 ∨ n = 255 ∨ n = 65535 ∨ n = 4294967295 := by
      rcases hn with h | h | h | h <;> omega
    have hphi := ((power_two_successor_exact n).mpr hsix).1
    refine ⟨hphi, ?_⟩
    have h2 : (2 : ℕ).primeFactors = {2} := Nat.prime_two.primeFactors
    have h3 : (3 : ℕ).primeFactors = {3} := (by norm_num : Nat.Prime 3).primeFactors
    have h5 : (5 : ℕ).primeFactors = {5} := (by norm_num : Nat.Prime 5).primeFactors
    have h17 : (17 : ℕ).primeFactors = {17} := (by norm_num : Nat.Prime 17).primeFactors
    have h2pow (k : ℕ) (hk : k ≠ 0) : ((2 : ℕ)^k).primeFactors = {2} :=
      Nat.primeFactors_prime_pow hk Nat.prime_two
    rcases hn with rfl | rfl | rfl | rfl
    · simp [h2]
    · have heq : (3:ℕ)*(3+1) = 2^2*3 := by norm_num
      rw [heq, Nat.primeFactors_mul (by norm_num) (by norm_num), h2pow 2 (by norm_num), h3]
      decide
    · have heq : (15:ℕ)*(15+1) = (2^4*3)*5 := by norm_num
      rw [heq, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num), h2pow 4 (by norm_num), h3, h5]
      decide
    · have heq : (255:ℕ)*(255+1) = ((2^8*3)*5)*17 := by norm_num
      rw [heq, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num), h2pow 8 (by norm_num), h3, h5, h17]
      decide

/- ## Bounds using the product radical -/

/-- In any collision the index is at most the radical of the product of its neighbors. -/
theorem collision_le_radical {n : ℕ}
    (hphi : Nat.totient n = Nat.totient (n+1)) :
    n ≤ ∏ p ∈ (n*(n+1)).primeFactors, p := by
  have hnpos : 0 < n := by
    by_contra! h
    have hn0 : n = 0 := by omega
    subst n
    norm_num at hphi
  let P := ∏ p ∈ n.primeFactors, p
  let Q := ∏ p ∈ (n+1).primeFactors, p
  let A := ∏ p ∈ n.primeFactors, (p-1)
  let B := ∏ p ∈ (n+1).primeFactors, (p-1)
  let a := A * Q
  let b := P * B
  have hPpos : 0 < P := by
    dsimp [P]
    apply Finset.prod_pos
    intro p hp
    exact (Nat.mem_primeFactors.mp hp).1.pos
  have hBpos : 0 < B := by
    dsimp [B]
    apply Finset.prod_pos
    intro p hp
    have := (Nat.mem_primeFactors.mp hp).1.two_le
    omega
  have hbpos : 0 < b := Nat.mul_pos hPpos hBpos
  have h1 : Nat.totient n * P = n * A := Nat.totient_mul_prod_primeFactors n
  have h2 : Nat.totient (n+1) * Q = (n+1) * B := Nat.totient_mul_prod_primeFactors (n+1)
  have hrel : n * a = (n+1) * b := by
    dsimp [a, b]
    calc
      n * (A * Q) = (n*A)*Q := by ring
      _ = (Nat.totient n * P)*Q := by rw [h1]
      _ = (Nat.totient (n+1) * Q)*P := by rw [hphi]; ring
      _ = ((n+1)*B)*P := by rw [h2]
      _ = (n+1)*(P*B) := by ring
  have hlt : b < a := by
    by_contra! hh
    have hmul := Nat.mul_le_mul_left n hh
    nlinarith
  have hdiff : n * (a-b) = b := by
    have hsum : n*a = n*b+b := by calc
      n*a = (n+1)*b := hrel
      _ = n*b+b := by ring
    rw [Nat.mul_sub_left_distrib, hsum]
    omega
  have hnb : n ≤ b := by
    calc
      n = n * 1 := by simp
      _ ≤ n * (a-b) := Nat.mul_le_mul_left n (by omega)
      _ = b := hdiff
  have hBQ : B ≤ Q := by
    dsimp [B, Q]
    apply Finset.prod_le_prod
    · intro p hp
      exact Nat.zero_le _
    · intro p hp
      exact Nat.sub_le p 1
  have hbPQ : b ≤ P*Q := Nat.mul_le_mul_left P hBQ
  have hcop : n.Coprime (n+1) := by simp
  have hPQ : (∏ p ∈ (n*(n+1)).primeFactors, p) = P*Q := by
    rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
  exact hnb.trans (hbPQ.trans_eq hPQ.symm)

/-- Except at the first collision, the product radical exceeds both adjacent inputs. -/
theorem collision_succ_lt_radical {n : ℕ} (hn : 1 < n)
    (hphi : Nat.totient n = Nat.totient (n+1)) :
    n+1 < ∏ p ∈ (n*(n+1)).primeFactors, p := by
  let R := ∏ p ∈ (n*(n+1)).primeFactors, p
  have hle : n ≤ R := collision_le_radical hphi
  have hprod0 : n*(n+1) ≠ 0 := by positivity
  have hcop : n.Coprime (n+1) := by simp
  have hcontr {p : ℕ} (hp : Nat.Prime p) (hp1 : p ∣ n) (hp2 : p ∣ n+1) : False := by
    apply hp.not_dvd_one
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hp1 hp2
  have hpR {p : ℕ} (hp : Nat.Prime p) (hd : p ∣ n*(n+1)) : p ∣ R := by
    exact Finset.dvd_prod_of_mem (fun x : ℕ => x) (Nat.mem_primeFactors.mpr ⟨hp, hd, hprod0⟩)
  have hneN : R ≠ n := by
    intro h
    obtain ⟨p, hp, hpn1⟩ := Nat.exists_prime_and_dvd (by omega : n+1 ≠ 1)
    have hpr := hpR hp (dvd_mul_of_dvd_right hpn1 n)
    rw [h] at hpr
    exact hcontr hp hpr hpn1
  have hneN1 : R ≠ n+1 := by
    intro h
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hpr := hpR hp (dvd_mul_of_dvd_left hpn (n+1))
    rw [h] at hpr
    exact hcontr hp hpn hpr
  omega

end Erdos1003.Partial

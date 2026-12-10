import FormalConjecturesUtil

/-!
# A binary prime-sign bound for positive integers

For each odd prime `p`, color a positive integer according to which half of the
nonzero residues modulo `p` contains its leading `p`-adic unit. At `p = 2`, use
whether the odd part is `1` or `3` modulo `4`.

Two distinct positive integers have different colors at some prime dividing
their sum. Consequently, if all prime divisors of distinct pair sums from a
finite positive set `A` belong to `S`, then `A.card ≤ 2 ^ S.card`.

This is a standalone foundational bound, not a solution of Erdős Problem 126.
-/

namespace PrimeSignBound

/-- The binary sign of the leading unit: halves modulo an odd prime, and
`1` versus `3` modulo `4` for the prime `2`. -/
def primeSign (p a : ℕ) : Bool :=
  if p = 2 then decide (a.divMaxPow 2 % 4 = 1)
  else decide (a.divMaxPow p % p ≤ p / 2)

/-- Removing powers of a prime commutes with multiplication by a factor not
divisible by that prime. -/
lemma divMaxPow_mul_of_not_dvd {p x g : ℕ} (hp : p.Prime) (hg : g ≠ 0)
    (hx : ¬ p ∣ x) : (x * g).divMaxPow p = x * g.divMaxPow p := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (dvd_zero p)
  have hmul : p ^ padicValNat p g * (x * g.divMaxPow p) = x * g := by
    rw [mul_left_comm, Nat.pow_padicValNat_mul_divMaxPow]
  have hunit : ¬ p ∣ x * g.divMaxPow p := by
    intro h
    exact (hp.dvd_mul.mp h).elim hx (Nat.not_dvd_divMaxPow hp.one_lt hg)
  exact congrArg Prod.snd
    (Nat.maxPowDvdDiv_of_pow_mul_eq (mul_ne_zero hx0 hg) hmul hunit)

/-- A prime dividing the sum of two coprime integers divides neither summand. -/
lemma not_dvd_summands {p x y : ℕ} (hp : p.Prime) (hxy : x.Coprime y)
    (hsum : p ∣ x + y) : ¬ p ∣ x ∧ ¬ p ∣ y := by
  constructor
  · intro hx
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hx
      ((Nat.dvd_add_iff_right hx).mpr hsum) hxy
  · intro hy
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt
      ((Nat.dvd_add_iff_left hy).mpr hsum) hy hxy

/-- Opposite nonzero residues modulo an odd number lie in different halves. -/
lemma half_sign_ne {p u v : ℕ} (hodd : p % 2 = 1)
    (hu : ¬ p ∣ u) (hsum : p ∣ u + v) :
    decide (u % p ≤ p / 2) ≠ decide (v % p ≤ p / 2) := by
  have hres : u % p + v % p = p := by
    have h := Nat.add_mod_add_of_le_add_mod
      (Nat.le_mod_add_mod_of_dvd_add_of_not_dvd hsum hu)
    simpa only [Nat.mod_eq_zero_of_dvd hsum, zero_add] using h.symm
  intro h
  have hiff : (u % p ≤ p / 2) ↔ (v % p ≤ p / 2) := by
    simpa only [decide_eq_decide] using h
  omega

/-- Opposite odd residues modulo `4` are `1` and `3`. -/
lemma mod_four_sign_ne {u v : ℕ} (hu : ¬ 2 ∣ u) (hsum : 4 ∣ u + v) :
    decide (u % 4 = 1) ≠ decide (v % 4 = 1) := by
  have hu' : u % 2 ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hu
  have hsum' := Nat.mod_eq_zero_of_dvd hsum
  intro h
  have hiff : (u % 4 = 1) ↔ (v % 4 = 1) := by
    simpa only [decide_eq_decide] using h
  omega

/-- An odd prime divisor of a coprime sum separates the signs, even after
multiplication of both summands by the same positive integer. -/
lemma primeSign_ne_of_odd_prime_dvd {p x y g : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hg : g ≠ 0) (hxy : x.Coprime y) (hsum : p ∣ x + y) :
    primeSign p (x * g) ≠ primeSign p (y * g) := by
  obtain ⟨hx, hy⟩ := not_dvd_summands hp hxy hsum
  have hu : ¬ p ∣ x * g.divMaxPow p := by
    intro h
    exact (hp.dvd_mul.mp h).elim hx (Nat.not_dvd_divMaxPow hp.one_lt hg)
  have huv : p ∣ x * g.divMaxPow p + y * g.divMaxPow p := by
    rw [← add_mul]
    exact dvd_mul_of_dvd_left hsum _
  simpa only [primeSign, if_neg hp2, divMaxPow_mul_of_not_dvd hp hg hx,
    divMaxPow_mul_of_not_dvd hp hg hy] using
    half_sign_ne (hp.eq_two_or_odd.resolve_left hp2) hu huv

/-- Divisibility of a coprime sum by `4` separates the signs at `2`, even after
multiplication of both summands by the same positive integer. -/
lemma primeSign_ne_of_four_dvd {x y g : ℕ} (hg : g ≠ 0) (hxy : x.Coprime y)
    (hsum : 4 ∣ x + y) : primeSign 2 (x * g) ≠ primeSign 2 (y * g) := by
  have htwo : 2 ∣ x + y := dvd_trans (by norm_num : 2 ∣ 4) hsum
  obtain ⟨hx, hy⟩ := not_dvd_summands Nat.prime_two hxy htwo
  have hu : ¬ 2 ∣ x * g.divMaxPow 2 := by
    intro h
    exact (Nat.prime_two.dvd_mul.mp h).elim hx (Nat.not_dvd_divMaxPow (by decide) hg)
  have huv : 4 ∣ x * g.divMaxPow 2 + y * g.divMaxPow 2 := by
    rw [← add_mul]
    exact dvd_mul_of_dvd_left hsum _
  simpa [primeSign, divMaxPow_mul_of_not_dvd Nat.prime_two hg hx,
    divMaxPow_mul_of_not_dvd Nat.prime_two hg hy] using mod_four_sign_ne hu huv

/-- An integer greater than `2` has an odd prime divisor or is divisible by `4`. -/
lemma four_dvd_or_exists_odd_prime {n : ℕ} (hn : 2 < n) :
    4 ∣ n ∨ ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ n := by
  by_cases hfour : 4 ∣ n
  · exact Or.inl hfour
  right
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  by_cases hp2 : p = 2
  · subst p
    obtain ⟨k, rfl⟩ := hpn
    obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    refine ⟨q, hq, ?_, dvd_mul_of_dvd_right hqk 2⟩
    intro hq2
    apply hfour
    rw [hq2] at hqk
    exact Nat.mul_dvd_mul_left 2 hqk
  · exact ⟨p, hp, hp2, hpn⟩

/-- Distinct positive integers have different binary signs at some prime
which divides their sum. -/
theorem exists_prime_sign_ne {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∃ p, p.Prime ∧ p ∣ a + b ∧ primeSign p a ≠ primeSign p b := by
  obtain ⟨g, x, y, hg, hxy, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have hx : 0 < x := by nlinarith
  have hy : 0 < y := by nlinarith
  have hne : x ≠ y := by
    intro h
    exact hab (congrArg (fun z => z * g) h)
  have hsum : 2 < x + y := by omega
  rcases four_dvd_or_exists_odd_prime hsum with hfour | ⟨p, hp, hp2, hpdvd⟩
  · refine ⟨2, Nat.prime_two, ?_, primeSign_ne_of_four_dvd (ne_of_gt hg) hxy hfour⟩
    rw [← add_mul]
    exact dvd_mul_of_dvd_left (dvd_trans (by norm_num : 2 ∣ 4) hfour) _
  · refine ⟨p, hp, ?_, primeSign_ne_of_odd_prime_dvd hp hp2 (ne_of_gt hg) hxy hpdvd⟩
    rw [← add_mul]
    exact dvd_mul_of_dvd_left hpdvd _

/-- If `S` contains every prime divisor of every sum of two distinct elements
of a positive finite set `A`, then `A` has at most `2 ^ S.card` elements.
No primality assumption on the other elements of `S` is needed. -/
theorem card_le_two_pow_card (A S : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a)
    (hsupport : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      ∀ p, p.Prime → p ∣ a + b → p ∈ S) :
    A.card ≤ 2 ^ S.card := by
  let f : A → (S → Bool) := fun a p => primeSign p a
  have hinj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    by_contra hab
    obtain ⟨p, hp, hpdvd, hsign⟩ :=
      exists_prime_sign_ne (hpos a a.property) (hpos b b.property) hab
    have hpS : p ∈ S := hsupport a a.property b b.property hab p hp hpdvd
    exact hsign (congrFun h ⟨p, hpS⟩)
  simpa using Fintype.card_le_of_injective f hinj

/-- The set of all primes dividing a sum of two distinct elements of `A`. -/
def pairSumPrimes (A : Finset ℕ) : Finset ℕ :=
  A.offDiag.biUnion fun ab => (ab.1 + ab.2).primeFactors

/-- The bound for the exact prime support of all distinct pair sums. -/
theorem card_le_two_pow_card_pairSumPrimes (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) :
    A.card ≤ 2 ^ (pairSumPrimes A).card := by
  apply card_le_two_pow_card A (pairSumPrimes A) hpos
  intro a ha b hb hab p hp hpdvd
  exact Finset.mem_biUnion.mpr
    ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩,
      Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by have := hpos a ha; omega⟩⟩

/-- The same bound expressed using the prime factors of the product over
`A.offDiag`, matching the pair-sum product used in the Erdős 126 statement.
This conclusion is only the foundational exponential bound. -/
theorem card_le_two_pow_card_primeFactors_prod (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) :
    A.card ≤ 2 ^ (∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card := by
  have hprod : (∏ ab ∈ A.offDiag, (ab.1 + ab.2)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro ab hab
    have := hpos ab.1 (Finset.mem_offDiag.mp hab).1
    omega
  apply card_le_two_pow_card A _ hpos
  intro a ha b hb hab p hp hpdvd
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hprod⟩
  exact hpdvd.trans (Finset.dvd_prod_of_mem (fun ab : ℕ × ℕ => ab.1 + ab.2)
    (a := (a, b)) (s := A.offDiag) (Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩))

end PrimeSignBound

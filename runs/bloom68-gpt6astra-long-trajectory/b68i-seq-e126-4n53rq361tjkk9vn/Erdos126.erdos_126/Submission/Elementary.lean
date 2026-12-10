import FormalConjecturesUtil

/-!
# An elementary bound for prime factors of pairwise sums

For a finite set `A` of natural numbers, `Erdos126.elementary_bound` proves
`A.card ≤ 2 ^ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card + 1`.
This is only the elementary bound, not the asymptotic assertion of Erdős problem 126.

After removing zero, assign one Boolean bit at each prime divisor of the product.
The bits distinguish the two halves of the nonzero residues of the prime-free part
at odd primes, and the residues `1` and `3` modulo `4` at `2`. Equal signatures force
`a + b ∣ 2 * a.gcd b`, hence `a = b`. Counting signatures gives the bound.

We use `a.factorization p` for the prime exponent; `Nat.factorization_def` identifies
it with `padicValNat p a` whenever `p` is prime.
-/

namespace Erdos126.Elementary

/-- The bit attached to the prime `p` and the positive integer `a`.
For odd primes it records a half of the nonzero residue classes; for `2`
it records the odd part modulo `4`. -/
def primeBit (p a : ℕ) : Bool :=
  if p = 2 then decide ((a / p ^ a.factorization p) % 4 = 1)
  else decide ((a / p ^ a.factorization p) % p ≤ p / 2)

lemma not_dvd_add_of_same_half {p u v : ℕ} (hp : 0 < p) (hodd : p % 2 = 1)
    (hu : ¬p ∣ u) (hv : ¬p ∣ v)
    (h : (u % p ≤ p / 2 ↔ v % p ≤ p / 2)) : ¬p ∣ u + v := by
  intro hd
  have hu0 : u % p ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hu
  have hv0 : v % p ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hv
  have hu_lt := Nat.mod_lt u hp
  have hv_lt := Nat.mod_lt v hp
  have hadd : (u % p + v % p) % p = 0 := by
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hd
  have hsum : u % p + v % p = p :=
    Nat.eq_of_dvd_of_lt_two_mul (by omega) (Nat.dvd_of_mod_eq_zero hadd) (by omega)
  omega

lemma not_four_dvd_add_of_same_odd_bit {u v : ℕ} (hu : ¬2 ∣ u) (hv : ¬2 ∣ v)
    (h : (u % 4 = 1 ↔ v % 4 = 1)) : ¬4 ∣ u + v := by
  simp only [Nat.dvd_iff_mod_eq_zero] at hu hv ⊢
  omega

/-- Unequal prime exponents cannot increase under addition. -/
lemma factorization_add_le_of_lt {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a.factorization p < b.factorization p) :
    (a + b).factorization p ≤ a.factorization p := by
  by_contra h
  have hs : a + b ≠ 0 := by omega
  have hsum : p ^ (a.factorization p + 1) ∣ a + b :=
    (hp.pow_dvd_iff_le_factorization hs).mpr (by omega)
  have hpb : p ^ (a.factorization p + 1) ∣ b :=
    (hp.pow_dvd_iff_le_factorization hb).mpr (by omega)
  exact Nat.pow_succ_factorization_not_dvd ha hp ((Nat.dvd_add_iff_left hpb).mpr hsum)

/-- For equal exponents, equal bits allow no extra odd prime factor, and at
most one extra factor of `2`. -/
lemma factorization_add_le_of_eq {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a.factorization p = b.factorization p) (hbit : primeBit p a = primeBit p b) :
    (a + b).factorization p ≤ a.factorization p + (2 : ℕ).factorization p := by
  let u := a / p ^ a.factorization p
  let v := b / p ^ b.factorization p
  have hau : p ^ a.factorization p * u = a := Nat.ordProj_mul_ordCompl_eq_self a p
  have hbv : p ^ b.factorization p * v = b := Nat.ordProj_mul_ordCompl_eq_self b p
  have hu : ¬p ∣ u := Nat.not_dvd_ordCompl hp ha
  have hv : ¬p ∣ v := Nat.not_dvd_ordCompl hp hb
  have hu_pos : 0 < u := Nat.ordCompl_pos p ha
  have huv : u + v ≠ 0 := (add_pos_of_pos_of_nonneg hu_pos (Nat.zero_le v)).ne'
  have hsum : a + b = p ^ a.factorization p * (u + v) := by
    rw [mul_add, hau, hab, hbv]
  rw [hsum, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) huv, Finsupp.add_apply,
    Nat.factorization_pow_self hp]
  apply Nat.add_le_add_left
  by_cases htwo : p = 2
  · subst p
    have heq : (u % 4 = 1 ↔ v % 4 = 1) := by
      simpa only [primeBit, ↓reduceIte, decide_eq_decide] using hbit
    have h4 : ¬4 ∣ u + v := not_four_dvd_add_of_same_odd_bit hu hv heq
    rw [Nat.prime_two.factorization_self]
    by_contra h
    have hd : (2 : ℕ) ^ 2 ∣ u + v :=
      (Nat.prime_two.pow_dvd_iff_le_factorization huv).mpr (by omega)
    exact h4 (by simpa using hd)
  · have heq : (u % p ≤ p / 2 ↔ v % p ≤ p / 2) := by
      simpa only [primeBit, if_neg htwo, decide_eq_decide] using hbit
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left htwo
    rw [Nat.factorization_eq_zero_of_not_dvd
      (not_dvd_add_of_same_half hp.pos hodd hu hv heq)]
    exact Nat.zero_le _

/-- The valuation bound for two integers with the same bit at `p`. -/
lemma factorization_add_le {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hbit : primeBit p a = primeBit p b) :
    (a + b).factorization p ≤ (2 : ℕ).factorization p +
      min (a.factorization p) (b.factorization p) := by
  rcases lt_trichotomy (a.factorization p) (b.factorization p) with hlt | heq | hgt
  · have h := factorization_add_le_of_lt hp ha hb hlt
    rw [min_eq_left hlt.le]
    omega
  · simpa only [min_eq_left heq.le, Nat.add_comm] using
      factorization_add_le_of_eq hp ha hb heq hbit
  · have h := factorization_add_le_of_lt hp hb ha hgt
    rw [add_comm b a] at h
    rw [min_eq_right hgt.le]
    omega

/-- If the signatures agree at every prime divisor of `a + b`, then the
sum divides twice the greatest common divisor. -/
lemma add_dvd_two_gcd_of_same_bits {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hbits : ∀ p : ℕ, p.Prime → p ∣ a + b → primeBit p a = primeBit p b) :
    a + b ∣ 2 * a.gcd b := by
  have hg : a.gcd b ≠ 0 := (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)).ne'
  apply (Nat.factorization_prime_le_iff_dvd (by omega)
    (mul_ne_zero (by decide) hg)).mp
  intro p hp
  rw [Nat.factorization_mul (by decide) hg, Finsupp.add_apply,
    Nat.factorization_gcd ha hb, Finsupp.inf_apply]
  by_cases hd : p ∣ a + b
  · exact factorization_add_le hp ha hb (hbits p hp hd)
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

/-- Positive integers are separated by their bits at the prime divisors of
their sum. -/
lemma eq_of_same_bits {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hbits : ∀ p : ℕ, p.Prime → p ∣ a + b → primeBit p a = primeBit p b) :
    a = b := by
  have hd := add_dvd_two_gcd_of_same_bits ha hb hbits
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
  have hs : a + b ≤ 2 * a.gcd b := Nat.le_of_dvd (by omega) hd
  have hga := Nat.gcd_le_left b (Nat.pos_of_ne_zero ha)
  have hgb := Nat.gcd_le_right a (Nat.pos_of_ne_zero hb)
  omega

/-- A finite set of positive integers whose pairwise sums have all prime
divisors in `S` has at most `2 ^ S.card` elements. -/
lemma card_le_two_pow_of_prime_support (A S : Finset ℕ)
    (hpos : ∀ a ∈ A, a ≠ 0)
    (hsupport : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    A.card ≤ 2 ^ S.card := by
  classical
  let signature : A → (S → Bool) := fun a p => primeBit p a
  have hinj : Function.Injective signature := by
    intro a b hab
    apply Subtype.ext
    by_cases heq : (a : ℕ) = (b : ℕ)
    · exact heq
    · have ha : (a : ℕ) ≠ 0 := hpos a a.property
      have hb : (b : ℕ) ≠ 0 := hpos b b.property
      apply eq_of_same_bits ha hb
      intro p hp hd
      have hsum : (a : ℕ) + (b : ℕ) ≠ 0 := by omega
      have hmem : p ∈ S :=
        hsupport a a.property b b.property heq (hp.mem_primeFactors hd hsum)
      exact congrFun hab ⟨p, hmem⟩
  simpa using Fintype.card_le_of_injective signature hinj

end Erdos126.Elementary

namespace Erdos126

/-- The elementary exponential bound for the number of distinct prime factors
of the product of all off-diagonal pairwise sums. The possible element `0`
accounts for the extra `1`. -/
theorem elementary_bound (A : Finset ℕ) :
    A.card ≤ 2 ^ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card + 1 := by
  classical
  let P := ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)
  have hP : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro x hx
    have hne := (Finset.mem_offDiag.mp hx).2.2
    change x.1 + x.2 ≠ 0
    omega
  have hcard : (A.erase 0).card ≤ 2 ^ P.primeFactors.card := by
    apply Elementary.card_le_two_pow_of_prime_support
    · intro a ha
      exact (Finset.mem_erase.mp ha).1
    · intro a ha b hb hab
      apply Nat.primeFactors_mono ?_ hP
      exact Finset.dvd_prod_of_mem (fun x : ℕ × ℕ => x.1 + x.2)
        (show (a, b) ∈ A.offDiag from Finset.mem_offDiag.mpr
          ⟨(Finset.mem_erase.mp ha).2, (Finset.mem_erase.mp hb).2, hab⟩)
  have hA : A.card ≤ (A.erase 0).card + 1 := by
    by_cases h0 : 0 ∈ A
    · exact (Finset.card_erase_add_one h0).symm.le
    · rw [Finset.erase_eq_of_notMem h0]
      omega
  exact hA.trans (Nat.add_le_add_right hcard 1)

end Erdos126

#print axioms Erdos126.elementary_bound

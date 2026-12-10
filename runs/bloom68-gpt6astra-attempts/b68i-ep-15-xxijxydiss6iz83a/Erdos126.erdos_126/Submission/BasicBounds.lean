import FormalConjecturesUtil

/-!
# An elementary bound using the primes in pairwise sums

This standalone file proves that a finite set `A` of natural numbers has at most
`2 ^ s + 1` elements, where `s` is the number of prime factors of the product of
its off-diagonal pairwise sums. If all elements of `A` are positive, the stronger
bound `2 ^ s` holds.

The proof colors a positive integer by one bit at each prime: the half containing
the residue of its prime-free part for an odd prime, and its odd part modulo four
for the prime two. Equal colors force `a + b ∣ 2 * Nat.gcd a b`, hence `a = b`.

This is only an elementary logarithmic lower bound for the number of primes;
it does not establish a super-logarithmic asymptotic bound.
-/

namespace BasicBounds

open scoped BigOperators

noncomputable section

/-- The product of the sums over all ordered pairs of distinct elements. -/
def sumProduct (A : Finset ℕ) : ℕ :=
  ∏ ab ∈ A.offDiag, (ab.1 + ab.2)

/-- The finite set of primes occurring in off-diagonal pairwise sums. -/
def primeSupport (A : Finset ℕ) : Finset ℕ :=
  (sumProduct A).primeFactors

/-- One bit of the prime-free part of `a`: a half-residue bit at odd primes,
and the distinction between one and three modulo four at two. -/
def primeBit (p a : ℕ) : Bool :=
  if p = 2 then decide (ordCompl[p] a % 4 = 1)
  else decide (ordCompl[p] a % p ≤ p / 2)

private lemma not_dvd_add_of_same_half {p u v : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hu : ¬p ∣ u) (hv : ¬p ∣ v)
    (hbit : decide (u % p ≤ p / 2) = decide (v % p ≤ p / 2)) :
    ¬p ∣ u + v := by
  have hodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have hu0 : 0 < u % p := Nat.pos_of_ne_zero fun h ↦ hu (Nat.dvd_of_mod_eq_zero h)
  have hv0 : 0 < v % p := Nat.pos_of_ne_zero fun h ↦ hv (Nat.dvd_of_mod_eq_zero h)
  have hup : u % p < p := Nat.mod_lt u hp.pos
  have hvp : v % p < p := Nat.mod_lt v hp.pos
  have hiff := decide_eq_decide.mp hbit
  intro hdvd
  have hdvd' : p ∣ u % p + v % p := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hdvd
  have heq : u % p + v % p = p :=
    Nat.eq_of_dvd_of_lt_two_mul (by omega) hdvd' (by omega)
  by_cases hhalf : u % p ≤ p / 2
  · have := hiff.mp hhalf
    omega
  · have : ¬v % p ≤ p / 2 := fun h ↦ hhalf (hiff.mpr h)
    omega

private lemma not_four_dvd_add_of_same_bit {u v : ℕ}
    (hu : ¬2 ∣ u) (hv : ¬2 ∣ v)
    (hbit : decide (u % 4 = 1) = decide (v % 4 = 1)) :
    ¬4 ∣ u + v := by
  have hu' : u % 2 ≠ 0 := fun h ↦ hu (Nat.dvd_of_mod_eq_zero h)
  have hv' : v % 2 ≠ 0 := fun h ↦ hv (Nat.dvd_of_mod_eq_zero h)
  have hiff := decide_eq_decide.mp hbit
  intro hdvd
  have hs := Nat.mod_eq_zero_of_dvd hdvd
  omega

private lemma factorization_add_le_of_lt {p a b : ℕ}
    (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : a.factorization p < b.factorization p) :
    (a + b).factorization p ≤ a.factorization p := by
  have hbdiv : p ^ (a.factorization p + 1) ∣ b :=
    (hp.pow_dvd_iff_le_factorization hb).mpr (by omega)
  have hnot : ¬p ^ (a.factorization p + 1) ∣ a + b := by
    intro h
    exact Nat.pow_succ_factorization_not_dvd ha hp
      ((Nat.dvd_add_iff_left hbdiv).mpr h)
  have hab : a + b ≠ 0 := by omega
  have hlt' : ¬a.factorization p + 1 ≤ (a + b).factorization p := by
    simpa only [hp.pow_dvd_iff_le_factorization hab] using hnot
  omega

private lemma factorization_add_of_eq {p a b : ℕ}
    (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (heq : a.factorization p = b.factorization p) :
    (a + b).factorization p = a.factorization p +
      (ordCompl[p] a + ordCompl[p] b).factorization p := by
  have hb' : p ^ a.factorization p * ordCompl[p] b = b := by
    rw [heq]
    exact Nat.ordProj_mul_ordCompl_eq_self b p
  have hsum : a + b = p ^ a.factorization p * (ordCompl[p] a + ordCompl[p] b) := by
    rw [mul_add, Nat.ordProj_mul_ordCompl_eq_self, hb']
  have hu : ordCompl[p] a + ordCompl[p] b ≠ 0 :=
    (add_pos (Nat.ordCompl_pos p ha) (Nat.ordCompl_pos p hb)).ne'
  rw [hsum, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu,
    Finsupp.add_apply, Nat.factorization_pow_self hp]

/-- At a prime where the colors agree, the exponent of the sum is at most
that of the gcd, with an extra one allowed only at the prime two. -/
lemma factorization_add_le_of_same_bit {p a b : ℕ}
    (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hbit : primeBit p a = primeBit p b) :
    (a + b).factorization p ≤
      min (a.factorization p) (b.factorization p) + (2 : ℕ).factorization p := by
  rcases lt_trichotomy (a.factorization p) (b.factorization p) with hlt | heq | hgt
  · rw [min_eq_left hlt.le]
    exact (factorization_add_le_of_lt hp ha hb hlt).trans (Nat.le_add_right _ _)
  · have hunit : (ordCompl[p] a + ordCompl[p] b).factorization p ≤
        (2 : ℕ).factorization p := by
      by_cases hp2 : p = 2
      · subst p
        have hbit' : decide (ordCompl[2] a % 4 = 1) =
            decide (ordCompl[2] b % 4 = 1) := by
          simpa [primeBit] using hbit
        have hnot := not_four_dvd_add_of_same_bit
          (Nat.not_dvd_ordCompl Nat.prime_two ha)
          (Nat.not_dvd_ordCompl Nat.prime_two hb) hbit'
        have hu : ordCompl[2] a + ordCompl[2] b ≠ 0 :=
          (add_pos (Nat.ordCompl_pos 2 ha) (Nat.ordCompl_pos 2 hb)).ne'
        have hval : ¬2 ≤ (ordCompl[2] a + ordCompl[2] b).factorization 2 := by
          intro h
          apply hnot
          exact (Nat.prime_two.pow_dvd_iff_le_factorization hu).mpr h
        rw [Nat.Prime.factorization_self Nat.prime_two]
        omega
      · have hbit' : decide (ordCompl[p] a % p ≤ p / 2) =
            decide (ordCompl[p] b % p ≤ p / 2) := by
          simpa only [primeBit, if_neg hp2] using hbit
        have hnot := not_dvd_add_of_same_half hp hp2
          (Nat.not_dvd_ordCompl hp ha) (Nat.not_dvd_ordCompl hp hb) hbit'
        rw [Nat.factorization_eq_zero_of_not_dvd hnot]
        exact Nat.zero_le _
    calc
      (a + b).factorization p = a.factorization p +
          (ordCompl[p] a + ordCompl[p] b).factorization p :=
        factorization_add_of_eq hp ha hb heq
      _ ≤ a.factorization p + (2 : ℕ).factorization p := Nat.add_le_add_left hunit _
      _ = min (a.factorization p) (b.factorization p) + (2 : ℕ).factorization p := by
        rw [heq, min_self]
  · rw [min_eq_right hgt.le]
    have hle := factorization_add_le_of_lt hp hb ha hgt
    rw [Nat.add_comm b a] at hle
    exact hle.trans (Nat.le_add_right _ _)

/-- If the colors agree at every prime dividing a sum of positive integers,
that sum divides twice their gcd. -/
lemma sum_dvd_two_mul_gcd_of_same_bits {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hbits : ∀ p ∈ (a + b).primeFactors, primeBit p a = primeBit p b) :
    a + b ∣ 2 * Nat.gcd a b := by
  have hab : a + b ≠ 0 := by omega
  have hg : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha.ne'
  apply (Nat.factorization_prime_le_iff_dvd hab (mul_ne_zero (by decide) hg)).mp
  intro p hp
  by_cases hdiv : p ∣ a + b
  · rw [Nat.factorization_mul (by decide) hg, Finsupp.add_apply,
      Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply]
    change (a + b).factorization p ≤
      (2 : ℕ).factorization p + min (a.factorization p) (b.factorization p)
    rw [Nat.add_comm ((2 : ℕ).factorization p)]
    exact factorization_add_le_of_same_bit hp ha.ne' hb.ne'
      (hbits p (hp.mem_primeFactors hdiv hab))
  · rw [Nat.factorization_eq_zero_of_not_dvd hdiv]
    exact Nat.zero_le _

/-- Two positive integers with the same colors at the prime factors of their
sum must be equal. -/
lemma eq_of_same_bits {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hbits : ∀ p ∈ (a + b).primeFactors, primeBit p a = primeBit p b) : a = b := by
  have hdvd := sum_dvd_two_mul_gcd_of_same_bits ha hb hbits
  have hgpos : 0 < 2 * Nat.gcd a b :=
    Nat.mul_pos (by decide) (Nat.gcd_pos_of_pos_left b ha)
  have hle := Nat.le_of_dvd hgpos hdvd
  have hga := Nat.gcd_le_left b ha
  have hgb := Nat.gcd_le_right a hb
  omega

/-- A positive finite set whose pairwise sums have all their prime factors in
`S` injects into the Boolean functions on `S`. -/
theorem card_le_two_pow_of_primeFactors_subset {A S : Finset ℕ}
    (hpos : ∀ a ∈ A, 0 < a)
    (hsupport : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    A.card ≤ 2 ^ S.card := by
  let color : A → (S → Bool) := fun a p ↦ primeBit p.val a.val
  have hinj : Function.Injective color := by
    intro a b hcolor
    apply Subtype.ext
    by_cases heq : a.val = b.val
    · exact heq
    · apply eq_of_same_bits (hpos a.val a.property) (hpos b.val b.property)
      intro p hp
      exact congrFun hcolor ⟨p, hsupport a.val a.property b.val b.property heq hp⟩
  have hcard := Fintype.card_le_of_injective color hinj
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using hcard

/-- No factor in the off-diagonal sum product vanishes, even when zero belongs
 to the original set. -/
lemma sumProduct_ne_zero (A : Finset ℕ) : sumProduct A ≠ 0 := by
  unfold sumProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro ab hab
  have hne := (Finset.mem_offDiag.mp hab).2.2
  omega

/-- The prime factors of any off-diagonal sum are in the prime support of
 the whole set. -/
lemma primeFactors_add_subset_primeSupport {A : Finset ℕ} {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (a + b).primeFactors ⊆ primeSupport A := by
  apply Nat.primeFactors_mono ?_ (sumProduct_ne_zero A)
  exact Finset.dvd_prod_of_mem (fun ab : ℕ × ℕ ↦ ab.1 + ab.2)
    (show (a, b) ∈ A.offDiag from Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)

/-- A positive finite set has at most `2 ^ s` elements, where `s` counts the
 distinct prime factors of its off-diagonal sum product. -/
theorem card_le_two_pow_primeFactors_of_pos (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) :
    A.card ≤ 2 ^ (∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card := by
  change A.card ≤ 2 ^ (primeSupport A).card
  apply card_le_two_pow_of_primeFactors_subset hpos
  intro a ha b hb hab
  exact primeFactors_add_subset_primeSupport ha hb hab

/-- For an arbitrary finite set of naturals, allowing zero costs at most one
 additional element in the prime-support bound. -/
theorem card_le_two_pow_primeFactors_add_one (A : Finset ℕ) :
    A.card ≤ 2 ^ (∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card + 1 := by
  change A.card ≤ 2 ^ (primeSupport A).card + 1
  have hpos : ∀ a ∈ A.erase 0, 0 < a := by
    intro a ha
    exact Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
  have hbound : (A.erase 0).card ≤ 2 ^ (primeSupport A).card := by
    apply card_le_two_pow_of_primeFactors_subset hpos
    intro a ha b hb hab
    exact primeFactors_add_subset_primeSupport
      (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab
  have hcard : A.card ≤ (A.erase 0).card + 1 := by
    by_cases hzero : 0 ∈ A
    · exact (Finset.card_erase_add_one hzero).ge
    · rw [Finset.erase_eq_of_notMem hzero]
      omega
  exact hcard.trans (Nat.add_le_add_right hbound 1)

end

end BasicBounds

import FormalConjecturesUtil

/-!
# An elementary bound for sets with restricted prime factors of pairwise sums

This file proves the elementary exponential bound underlying Erdős problem 126.
It does not prove the stronger asymptotic assertion in that problem.

For an odd prime, color a positive integer according to which half contains the
nonzero residue of its prime-free part. At the prime two, use its odd part modulo
four instead. Equal colors prevent extra divisibility of a sum, except for one
factor of two. Thus two positive integers with all colors equal and all prime
factors of their sum in the supporting set must be equal.
-/

namespace Erdos126.Aux

/-- The two local colors. Only the values at primes will be used. -/
def primeColor (p a : ℕ) : Bool :=
  if p = 2 then decide (ordCompl[p] a % 4 = 1)
  else decide (ordCompl[p] a % p ≤ p / 2)

/-- Unequal prime exponents do not cancel in a sum of positive naturals. -/
lemma factorization_add_eq_left_of_lt {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (h : a.factorization p < b.factorization p) :
    (a + b).factorization p = a.factorization p := by
  have hab : a + b ≠ 0 := by omega
  apply Nat.le_antisymm
  · by_contra! hgt
    have hbs : p ^ (a.factorization p + 1) ∣ b :=
      (hp.pow_dvd_iff_le_factorization hb).2 h
    have habs : p ^ (a.factorization p + 1) ∣ a + b :=
      (hp.pow_dvd_iff_le_factorization hab).2 hgt
    exact Nat.pow_succ_factorization_not_dvd ha hp ((Nat.dvd_add_left hbs).1 habs)
  · apply (hp.pow_dvd_iff_le_factorization hab).1
    exact dvd_add (Nat.ordProj_dvd a p)
      ((hp.pow_dvd_iff_le_factorization hb).2 h.le)

/-- The usual minimum formula when the two prime exponents differ. -/
lemma factorization_add_eq_min_of_ne {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (h : a.factorization p ≠ b.factorization p) :
    (a + b).factorization p = min (a.factorization p) (b.factorization p) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [factorization_add_eq_left_of_lt hp ha hb hlt, min_eq_left hlt.le]
  · rw [add_comm, factorization_add_eq_left_of_lt hp hb ha hgt, min_eq_right hgt.le]

/-- With equal prime exponents, factor out the common prime power. -/
lemma factorization_add_of_eq {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (_hb : b ≠ 0) (h : a.factorization p = b.factorization p) :
    (a + b).factorization p = a.factorization p +
      (ordCompl[p] a + ordCompl[p] b).factorization p := by
  have he : a + b = p ^ a.factorization p * (ordCompl[p] a + ordCompl[p] b) := by
    rw [mul_add, Nat.ordProj_mul_ordCompl_eq_self a p, h,
      Nat.ordProj_mul_ordCompl_eq_self b p]
  have hu : ordCompl[p] a + ordCompl[p] b ≠ 0 :=
    (Nat.add_pos_left (Nat.ordCompl_pos p ha) _).ne'
  rw [he, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu, Finsupp.add_apply,
    Nat.factorization_pow_self hp]

/-- Two nonzero residues in the same half modulo an odd prime cannot add to zero. -/
lemma not_dvd_add_of_same_half {p x y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hx : ¬ p ∣ x) (hy : ¬ p ∣ y)
    (h : (x % p ≤ p / 2) ↔ (y % p ≤ p / 2)) : ¬ p ∣ x + y := by
  intro hd
  have hx0 : x % p ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hx
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hsum := Nat.mod_add_mod_eq (a := x) (b := y) (c := p)
  rw [Nat.mod_eq_zero_of_dvd hd, zero_add] at hsum
  split_ifs at hsum with hsmall
  · omega
  · by_cases hlow : x % p ≤ p / 2
    · have hlow' := h.mp hlow
      omega
    · have hhigh : ¬ y % p ≤ p / 2 := fun h' => hlow (h.mpr h')
      omega

/-- Odd integers with the same residue color modulo four have sum not divisible by four. -/
lemma not_four_dvd_add_of_same_residue_color {x y : ℕ}
    (_hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y)
    (h : (x % 4 = 1) ↔ (y % 4 = 1)) : ¬ 4 ∣ x + y := by
  rw [Nat.dvd_iff_mod_eq_zero] at _hx hy ⊢
  omega

/-- The local exponent bound supplied by equality of colors. -/
lemma factorization_add_le_of_primeColor_eq {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : primeColor p a = primeColor p b) :
    (a + b).factorization p ≤
      min (a.factorization p) (b.factorization p) + if p = 2 then 1 else 0 := by
  by_cases hv : a.factorization p = b.factorization p
  · have hmin : min (a.factorization p) (b.factorization p) = a.factorization p :=
      min_eq_left hv.le
    rw [hmin, factorization_add_of_eq hp ha hb hv]
    apply Nat.add_le_add_left
    have hna := Nat.not_dvd_ordCompl hp ha
    have hnb := Nat.not_dvd_ordCompl hp hb
    by_cases hp2 : p = 2
    · subst p
      simp only [primeColor, ↓reduceIte, decide_eq_decide] at hc
      simp only [↓reduceIte]
      have h4 := not_four_dvd_add_of_same_residue_color hna hnb hc
      have hu : ordCompl[2] a + ordCompl[2] b ≠ 0 := by
        have := Nat.ordCompl_pos 2 ha
        omega
      by_contra! hg
      have hd : 2 ^ 2 ∣ ordCompl[2] a + ordCompl[2] b :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hu).2 hg
      exact h4 (by simpa using hd)
    · simp only [primeColor, if_neg hp2, decide_eq_decide] at hc
      simp only [if_neg hp2]
      exact (Nat.factorization_eq_zero_of_not_dvd
        (not_dvd_add_of_same_half hp hp2 hna hnb hc)).le
  · rw [factorization_add_eq_min_of_ne hp ha hb hv]
    exact Nat.le_add_right _ _

/-- If all supporting prime colors agree, the sum divides twice the gcd. -/
lemma add_dvd_two_mul_gcd_of_primeColor_eq {S : Finset ℕ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hS : ∀ p, p.Prime → p ∣ a + b → p ∈ S)
    (hc : ∀ p ∈ S, primeColor p a = primeColor p b) :
    a + b ∣ 2 * a.gcd b := by
  have hab : a + b ≠ 0 := by omega
  have hg : a.gcd b ≠ 0 := (Nat.gcd_pos_of_pos_left b ha).ne'
  apply (Nat.factorization_prime_le_iff_dvd hab (mul_ne_zero (by decide) hg)).1
  intro p hp
  by_cases hd : p ∣ a + b
  · have hbound := factorization_add_le_of_primeColor_eq hp ha.ne' hb.ne'
      (hc p (hS p hp hd))
    have htwo : (2 : ℕ).factorization p = if p = 2 then 1 else 0 := by
      simp [Nat.prime_two.factorization, Finsupp.single_apply, eq_comm]
    rw [Nat.factorization_mul (by decide) hg, Finsupp.add_apply, htwo,
      Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply]
    simpa only [Nat.add_comm] using hbound
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

/-- Distinct positive naturals whose sum is supported on `S` have different color vectors. -/
lemma eq_of_primeColor_eq {S : Finset ℕ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hS : ∀ p, p.Prime → p ∣ a + b → p ∈ S)
    (hc : ∀ p ∈ S, primeColor p a = primeColor p b) : a = b := by
  have hd := add_dvd_two_mul_gcd_of_primeColor_eq ha hb hS hc
  have hg : 0 < 2 * a.gcd b := Nat.mul_pos (by decide) (Nat.gcd_pos_of_pos_left b ha)
  have hle := Nat.le_of_dvd hg hd
  have hga := Nat.gcd_le_left b ha
  have hgb := Nat.gcd_le_right a hb
  omega

/-- The elementary bound for positive sets, in a prime-divisibility formulation.
The supporting finite set `S` need not consist only of primes. -/
theorem card_le_two_pow_card_of_prime_dvd {A S : Finset ℕ}
    (hA : ∀ a ∈ A, 0 < a)
    (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ p, p.Prime → p ∣ a + b → p ∈ S) :
    A.card ≤ 2 ^ S.card := by
  classical
  let f : A → (S → Bool) := fun a p => primeColor p.val a.val
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    apply hne
    apply eq_of_primeColor_eq (hA a.val a.property) (hA b.val b.property)
      (hS a.val a.property b.val b.property hne)
    intro p hp
    exact congrFun hab ⟨p, hp⟩
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using hcard

/-- A positive finite set has at most `2 ^ S.card` elements if every prime factor
of every sum of two distinct elements belongs to `S`. -/
theorem card_le_two_pow_card {A S : Finset ℕ}
    (hA : ∀ a ∈ A, 0 < a)
    (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    A.card ≤ 2 ^ S.card := by
  apply card_le_two_pow_card_of_prime_dvd hA
  intro a ha b hb hab p hp hd
  exact hS a ha b hb hab (Nat.mem_primeFactors.mpr ⟨hp, hd, by
    have := hA a ha
    omega⟩)

/-- Allowing zero costs at most one additional element. -/
theorem card_le_two_pow_card_add_one {A S : Finset ℕ}
    (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    A.card ≤ 2 ^ S.card + 1 := by
  have hbound : (A.erase 0).card ≤ 2 ^ S.card := by
    apply card_le_two_pow_card
    · intro a ha
      have := (Finset.mem_erase.mp ha).1
      omega
    · intro a ha b hb hab
      exact hS a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
  by_cases hz : 0 ∈ A
  · rw [← Finset.card_erase_add_one hz]
    exact Nat.add_le_add_right hbound 1
  · rw [Finset.erase_eq_of_notMem hz] at hbound
    omega

/-- The version allowing zero, with the support hypothesis expressed by divisibility. -/
theorem card_le_two_pow_card_add_one_of_prime_dvd {A S : Finset ℕ}
    (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ p, p.Prime → p ∣ a + b → p ∈ S) :
    A.card ≤ 2 ^ S.card + 1 := by
  apply card_le_two_pow_card_add_one
  intro a ha b hb hab p hp
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  exact hS a ha b hb hab p hpp hpd

/-- The off-diagonal sum product is nonzero, even when zero belongs to the set. -/
lemma offDiag_sum_prod_ne_zero (A : Finset ℕ) :
    (∏ ab ∈ A.offDiag, (ab.1 + ab.2)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro ab hab
  have hne := (Finset.mem_offDiag.mp hab).2.2
  omega

/-- Every prime factor of a distinct pair's sum occurs in the off-diagonal product. -/
lemma primeFactors_add_subset_offDiag_sum_prod {A : Finset ℕ} {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (a + b).primeFactors ⊆ (∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors := by
  apply Nat.primeFactors_mono _ (offDiag_sum_prod_ne_zero A)
  exact Finset.dvd_prod_of_mem (fun ab : ℕ × ℕ => ab.1 + ab.2) (a := (a, b))
    (Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)

/-- The positive-set bound specialized to the prime support of the off-diagonal product. -/
theorem card_le_two_pow_card_primeFactors_offDiag_sum_prod {A : Finset ℕ}
    (hA : ∀ a ∈ A, 0 < a) :
    A.card ≤ 2 ^ (∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card := by
  apply card_le_two_pow_card hA
  intro a ha b hb hab
  exact primeFactors_add_subset_offDiag_sum_prod ha hb hab

/-- The elementary bound in the exact off-diagonal-product setting of Erdős problem 126.
This exponential bound alone does not give the stronger asymptotic assertion of that problem. -/
theorem card_le_two_pow_card_primeFactors_offDiag_sum_prod_add_one (A : Finset ℕ) :
    A.card ≤ 2 ^ (∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card + 1 := by
  apply card_le_two_pow_card_add_one
  intro a ha b hb hab
  exact primeFactors_add_subset_offDiag_sum_prod ha hb hab

end Erdos126.Aux

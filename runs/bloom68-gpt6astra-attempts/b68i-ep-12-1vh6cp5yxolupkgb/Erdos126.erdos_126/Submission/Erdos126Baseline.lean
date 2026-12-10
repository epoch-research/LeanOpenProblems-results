import FormalConjecturesUtil

/-!
# An elementary baseline for Erdős problem 126

For a finite set `A` of positive natural numbers, let `k` be the number of distinct
prime divisors of the product of `a + b` over distinct `a, b ∈ A`. We prove
`A.card ≤ 2 ^ k`. Allowing zero gives `A.card ≤ 2 ^ k + 1`.

The proof colors a positive integer with one bit for each supporting prime. At
an odd prime `p`, the bit records the half containing the nonzero residue of its
`p`-free part. At `2`, it distinguishes odd parts congruent to `1` and `3` modulo
`4`. To separate two integers, divide them by their gcd: the coprime parts have
sum greater than `2`, hence an odd prime divisor or a factor `4`. Their original
integers have different bits at that prime.

This is only the elementary exponential bound, not the asymptotic assertion in
Erdős problem 126. This file does not import or modify `Submission.Spec`.
The definitions `pairProd` and `countPrimes` agree with those in
`Erdos126Investigation.lean`; they are repeated here to keep this file standalone.
-/

namespace Erdos126Baseline

open Finset Nat

/-- The product over ordered pairs of distinct elements. Repeating an unordered
pair has no effect on the set of prime divisors. -/
def pairProd (A : Finset ℕ) : ℕ := ∏ ab ∈ A.offDiag, (ab.1 + ab.2)

/-- Number of distinct prime divisors of the pair-sum product. -/
def countPrimes (A : Finset ℕ) : ℕ := (pairProd A).primeFactors.card

lemma pairProd_ne_zero (A : Finset ℕ) : pairProd A ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro ab hab
  have hne := (Finset.mem_offDiag.mp hab).2.2
  omega

lemma prime_mem_pairProd_of_dvd_sum {A : Finset ℕ} {a b p : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hp : p.Prime)
    (hdvd : p ∣ a + b) : p ∈ (pairProd A).primeFactors := by
  apply Nat.mem_primeFactors.mpr
  refine ⟨hp, ?_, pairProd_ne_zero A⟩
  have hmem : (a, b) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
  exact hdvd.trans (Finset.dvd_prod_of_mem (fun ab : ℕ × ℕ ↦ ab.1 + ab.2) hmem)

lemma pairProd_dvd_of_subset {A B : Finset ℕ} (hAB : A ⊆ B) :
    pairProd A ∣ pairProd B :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.offDiag_mono hAB)

lemma countPrimes_mono {A B : Finset ℕ} (hAB : A ⊆ B) :
    countPrimes A ≤ countPrimes B :=
  Finset.card_le_card (Nat.primeFactors_mono (pairProd_dvd_of_subset hAB)
    (pairProd_ne_zero B))

/-- Use modulus `4` at `2`, and modulus `p` at an odd prime. -/
def colorModulus (p : ℕ) : ℕ := if p = 2 then 4 else p

/-- A single bit, defined using the prime-free part `ordCompl[p] a`. -/
def primeColor (p a : ℕ) : Bool :=
  decide (2 * (ordCompl[p] a % colorModulus p) < colorModulus p)

lemma dvd_colorModulus (p : ℕ) : p ∣ colorModulus p := by
  by_cases hp : p = 2 <;> simp [colorModulus, hp]

lemma colorModulus_pos {p : ℕ} (hp : p.Prime) : 0 < colorModulus p := by
  by_cases hp2 : p = 2
  · simp [colorModulus, hp2]
  · simpa [colorModulus, hp2] using hp.pos

/-- Opposite nonzero residues, neither at the midpoint, lie in different halves. -/
lemma halfBit_ne_of_dvd_add {m u v : ℕ} (hm : 0 < m)
    (hu : ¬m ∣ u) (hv : ¬m ∣ v) (hmid : 2 * (u % m) ≠ m)
    (hsum : m ∣ u + v) :
    decide (2 * (u % m) < m) ≠ decide (2 * (v % m) < m) := by
  have hu0 : u % m ≠ 0 := fun h ↦ hu (Nat.dvd_of_mod_eq_zero h)
  have hv0 : v % m ≠ 0 := fun h ↦ hv (Nat.dvd_of_mod_eq_zero h)
  have hu_lt := Nat.mod_lt u hm
  have hv_lt := Nat.mod_lt v hm
  have hdiv : m ∣ u % m + v % m := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hsum
  have heq : u % m + v % m = m :=
    Nat.eq_of_dvd_of_lt_two_mul (by omega) hdiv (by omega)
  intro hbit
  have hiff : (2 * (u % m) < m) ↔ (2 * (v % m) < m) := by
    simpa only [decide_eq_decide] using hbit
  omega

lemma residue_ne_midpoint {p u : ℕ} (hp : p.Prime) (hu : ¬p ∣ u) :
    2 * (u % colorModulus p) ≠ colorModulus p := by
  by_cases hp2 : p = 2
  · subst p
    change 2 * (u % 4) ≠ 4
    have hmod : u % 4 % 2 = u % 2 := Nat.mod_mod_of_dvd u (by decide)
    have hu0 : u % 2 ≠ 0 := fun h ↦ hu (Nat.dvd_of_mod_eq_zero h)
    omega
  · simp only [colorModulus, if_neg hp2]
    have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    omega

/-- A divisibility of the sum of prime-free parts forces a bit difference. -/
lemma primeColor_ne_of_dvd_ordCompl_sum {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hsum : colorModulus p ∣ ordCompl[p] a + ordCompl[p] b) :
    primeColor p a ≠ primeColor p b := by
  have ha_free := Nat.not_dvd_ordCompl hp ha
  have hb_free := Nat.not_dvd_ordCompl hp hb
  exact halfBit_ne_of_dvd_add (colorModulus_pos hp)
    (fun h ↦ ha_free ((dvd_colorModulus p).trans h))
    (fun h ↦ hb_free ((dvd_colorModulus p).trans h))
    (residue_ne_midpoint hp ha_free) hsum

/-- A supporting prime of the sum of coprime parts separates their common multiples.
The modulus assumption handles the extra factor of `2` needed at the prime `2`. -/
lemma primeColor_ne_of_coprime_mul {p x y g : ℕ} (hp : p.Prime)
    (hx : x ≠ 0) (hy : y ≠ 0) (hg : g ≠ 0) (hxy : x.Coprime y)
    (hsum : colorModulus p ∣ x + y) :
    primeColor p (x * g) ≠ primeColor p (y * g) := by
  have hpdvd : p ∣ x + y := (dvd_colorModulus p).trans hsum
  have hpx : ¬p ∣ x := by
    intro h
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hxy h
      ((Nat.dvd_add_iff_right h).mpr hpdvd))
  have hpy : ¬p ∣ y := by
    intro h
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hxy
      ((Nat.dvd_add_iff_left h).mpr hpdvd) h)
  have hx_free : ordCompl[p] x = x :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd x hp).mpr (Or.inr hpx)
  have hy_free : ordCompl[p] y = y :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd y hp).mpr (Or.inr hpy)
  apply primeColor_ne_of_dvd_ordCompl_sum hp (mul_ne_zero hx hg) (mul_ne_zero hy hg)
  rw [Nat.ordCompl_mul, Nat.ordCompl_mul, hx_free, hy_free, ← Nat.add_mul]
  exact dvd_mul_of_dvd_left hsum _

/-- Distinct positive integers are separated at a prime dividing their sum. -/
theorem exists_prime_color_ne {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a + b ∧ primeColor p a ≠ primeColor p b := by
  obtain ⟨g, x, y, hgpos, hxy, hax, hby⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have hg : g ≠ 0 := hgpos.ne'
  have hx : x ≠ 0 := by
    intro hx
    simp [hx] at hax
    omega
  have hy : y ≠ 0 := by
    intro hy
    simp [hy] at hby
    omega
  have hne : x ≠ y := by
    intro heq
    apply hab
    rw [hax, hby, heq]
  have hsum : 2 < x + y := by omega
  obtain ⟨p, hp, hmod⟩ : ∃ p : ℕ, p.Prime ∧ colorModulus p ∣ x + y := by
    rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hsum with
      hfour | ⟨p, hp, hdvd, hodd⟩
    · exact ⟨2, Nat.prime_two, by simpa [colorModulus] using hfour⟩
    · have hp2 : p ≠ 2 := by
        have := Nat.odd_iff.mp hodd
        omega
      exact ⟨p, hp, by simpa [colorModulus, hp2] using hdvd⟩
  refine ⟨p, hp, ?_, ?_⟩
  · rw [hax, hby, ← Nat.add_mul]
    exact dvd_mul_of_dvd_left ((dvd_colorModulus p).trans hmod) _
  · rw [hax, hby]
    exact primeColor_ne_of_coprime_mul hp hx hy hg hxy hmod

/-- The elementary bound for a finite set of positive integers. -/
theorem card_le_two_pow_countPrimes (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) :
    A.card ≤ 2 ^ countPrimes A := by
  classical
  let color : A → ((pairProd A).primeFactors → Bool) :=
    fun a p ↦ primeColor p a
  have hinj : Function.Injective color := by
    intro a b heq
    apply Subtype.ext
    by_contra hab
    obtain ⟨p, hp, hdvd, hcolor⟩ :=
      exists_prime_color_ne (hA a a.property) (hA b b.property) hab
    have hmem := prime_mem_pairProd_of_dvd_sum a.property b.property hab hp hdvd
    exact hcolor (congrFun heq ⟨p, hmem⟩)
  simpa [countPrimes] using Fintype.card_le_of_injective color hinj

/-- Equivalently, the positive-set bound can be stated by excluding zero. -/
theorem card_le_two_pow_countPrimes_of_zero_not_mem (A : Finset ℕ) (hA : 0 ∉ A) :
    A.card ≤ 2 ^ countPrimes A := by
  apply card_le_two_pow_countPrimes A
  intro a ha
  by_contra hn
  have : a = 0 := by omega
  exact hA (this ▸ ha)

/-- Allowing zero costs at most one element. -/
theorem card_le_two_pow_countPrimes_add_one (A : Finset ℕ) :
    A.card ≤ 2 ^ countPrimes A + 1 := by
  have hpos := card_le_two_pow_countPrimes_of_zero_not_mem (A.erase 0)
    (Finset.notMem_erase 0 A)
  have hmono : 2 ^ countPrimes (A.erase 0) ≤ 2 ^ countPrimes A :=
    Nat.pow_le_pow_right (by decide) (countPrimes_mono (Finset.erase_subset 0 A))
  by_cases hzero : 0 ∈ A
  · have hcard := Finset.card_erase_add_one hzero
    omega
  · simpa [Finset.erase_eq_of_notMem hzero] using hpos.trans (Nat.le_add_right _ 1)

/-- Positive-set bound, with the product written out explicitly. -/
theorem card_le_two_pow_primeFactors (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) :
    A.card ≤ 2 ^ (∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card :=
  card_le_two_pow_countPrimes A hA

/-- Unrestricted natural-number version, with the product written out explicitly. -/
theorem card_le_two_pow_primeFactors_add_one (A : Finset ℕ) :
    A.card ≤ 2 ^ (∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card + 1 :=
  card_le_two_pow_countPrimes_add_one A


end Erdos126Baseline

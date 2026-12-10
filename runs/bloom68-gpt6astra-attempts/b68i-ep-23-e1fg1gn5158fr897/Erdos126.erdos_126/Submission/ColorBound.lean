import Submission.Extremal

/-!
# An elementary exponential bound from prime colors

A positive integer is given one Boolean color at each prime: for odd primes,
color its leading unit by the half of the nonzero residues in which it lies;
for the prime two, use the odd unit modulo four. Equal colors bound the prime
exponents of a sum, and agreement at all prime divisors forces equality.
-/

namespace Erdos126Aux

/-- The factor left after removing the full power of `p` from `a`. -/
def leadingUnit (p a : ℕ) : ℕ := a / p ^ a.factorization p

/-- One bit recording a half of the leading residues (modulo four at two). -/
def primeColor (p a : ℕ) : Bool :=
  if p = 2 then decide (leadingUnit p a % 4 = 1)
  else decide (2 * (leadingUnit p a % p) < p)

lemma leadingUnit_pos {a : ℕ} (p : ℕ) (ha : 0 < a) :
    0 < leadingUnit p a :=
  Nat.ordCompl_pos p (ne_of_gt ha)

lemma not_dvd_leadingUnit {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    ¬p ∣ leadingUnit p a :=
  Nat.not_dvd_ordCompl hp (ne_of_gt ha)

lemma pow_factorization_mul_leadingUnit (p a : ℕ) :
    p ^ a.factorization p * leadingUnit p a = a :=
  Nat.ordProj_mul_ordCompl_eq_self a p

/-- Two nonzero residues in the same half cannot add to zero at an odd prime. -/
lemma not_dvd_add_of_same_half {p u v : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hu : ¬p ∣ u) (hv : ¬p ∣ v)
    (hc : decide (2 * (u % p) < p) = decide (2 * (v % p) < p)) :
    ¬p ∣ u + v := by
  have hup : u % p < p := Nat.mod_lt _ hp.pos
  have hvp : v % p < p := Nat.mod_lt _ hp.pos
  have hu0 : u % p ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hu
  have hv0 : v % p ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hv
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hiff := decide_eq_decide.mp hc
  intro h
  have hmod : (u % p + v % p) % p = 0 := by
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd h
  have hdiv : p ∣ u % p + v % p := Nat.dvd_of_mod_eq_zero hmod
  have hge : p ≤ u % p + v % p := Nat.le_of_dvd (by omega) hdiv
  have heq : u % p + v % p = p := by
    obtain ⟨k, hk⟩ := hdiv
    have hk1 : k < 2 := by nlinarith
    have hk0 : k ≠ 0 := by intro hk0; simp [hk0] at hk; omega
    have : k = 1 := by omega
    simpa [this] using hk
  omega

/-- Equal colors of odd units prevent their sum from being divisible by four. -/
lemma not_four_dvd_add_of_same_color {u v : ℕ}
    (hu : ¬2 ∣ u) (hv : ¬2 ∣ v)
    (hc : decide (u % 4 = 1) = decide (v % 4 = 1)) :
    ¬4 ∣ u + v := by
  have hu2 : u % 2 ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hu
  have hv2 : v % 2 ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hv
  have hu4 := Nat.mod_lt u (by omega : 0 < 4)
  have hv4 := Nat.mod_lt v (by omega : 0 < 4)
  have humod : u % 4 % 2 = u % 2 := Nat.mod_mod_of_dvd _ (by decide)
  have hvmod : v % 4 % 2 = v % 2 := Nat.mod_mod_of_dvd _ (by decide)
  have hiff := decide_eq_decide.mp hc
  intro h
  have hmod : (u % 4 + v % 4) % 4 = 0 := by
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd h
  omega

/-- When the two exponents differ, a sum has at most the smaller exponent. -/
lemma factorization_add_le_of_lt {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a.factorization p < b.factorization p) :
    (a + b).factorization p ≤ a.factorization p := by
  by_contra h
  have hsum : p ^ (a.factorization p + 1) ∣ a + b :=
    (hp.pow_dvd_iff_le_factorization (by omega)).2 (by omega)
  have hpb : p ^ (a.factorization p + 1) ∣ b :=
    (hp.pow_dvd_iff_le_factorization (ne_of_gt hb)).2 (by omega)
  exact Nat.pow_succ_factorization_not_dvd (ne_of_gt ha) hp
    ((Nat.dvd_add_iff_left hpb).2 hsum)

/-- In the equal-exponent case the color controls the sum of the leading units. -/
lemma factorization_add_le_of_eq_of_primeColor_eq {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a.factorization p = b.factorization p)
    (hc : primeColor p a = primeColor p b) :
    (a + b).factorization p ≤ a.factorization p + (2 : ℕ).factorization p := by
  have hsum : a + b =
      p ^ a.factorization p * (leadingUnit p a + leadingUnit p b) := by
    calc
      a + b = p ^ a.factorization p * leadingUnit p a +
          p ^ b.factorization p * leadingUnit p b := by
        rw [pow_factorization_mul_leadingUnit, pow_factorization_mul_leadingUnit]
      _ = _ := by rw [← hab, Nat.mul_add]
  rw [hsum, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
    (ne_of_gt (add_pos (leadingUnit_pos p ha) (leadingUnit_pos p hb))),
    Finsupp.add_apply, Nat.factorization_pow_self hp]
  apply Nat.add_le_add_left
  by_cases hp2 : p = 2
  · subst p
    have h4 : ¬4 ∣ leadingUnit 2 a + leadingUnit 2 b :=
      not_four_dvd_add_of_same_color (not_dvd_leadingUnit hp ha)
        (not_dvd_leadingUnit hp hb) (by simpa [primeColor] using hc)
    rw [hp.factorization_self]
    by_contra h
    apply h4
    have hd : 2 ^ 2 ∣ leadingUnit 2 a + leadingUnit 2 b :=
      (hp.pow_dvd_iff_le_factorization
        (ne_of_gt (add_pos (leadingUnit_pos 2 ha) (leadingUnit_pos 2 hb)))).2 (by omega)
    exact hd
  · have hnd : ¬p ∣ leadingUnit p a + leadingUnit p b :=
      not_dvd_add_of_same_half hp hp2 (not_dvd_leadingUnit hp ha)
        (not_dvd_leadingUnit hp hb) (by simpa only [primeColor, if_neg hp2] using hc)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    exact Nat.zero_le _

/-- Equal prime colors bound the exponent in the sum by that in twice the gcd. -/
theorem factorization_add_le_of_primeColor_eq {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hc : primeColor p a = primeColor p b) :
    (a + b).factorization p ≤
      min (a.factorization p) (b.factorization p) + (2 : ℕ).factorization p := by
  rcases lt_trichotomy (a.factorization p) (b.factorization p) with h | h | h
  · rw [min_eq_left h.le]
    exact (factorization_add_le_of_lt hp ha hb h).trans (Nat.le_add_right _ _)
  · rw [← h, min_self]
    exact factorization_add_le_of_eq_of_primeColor_eq hp ha hb h hc
  · rw [min_eq_right h.le]
    have h' := factorization_add_le_of_lt hp hb ha h
    rw [Nat.add_comm b a] at h'
    exact h'.trans (Nat.le_add_right _ _)

/-- Agreement at every prime divisor of the sum forces it to divide twice the gcd. -/
theorem add_dvd_two_mul_gcd_of_primeColor_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ p : ℕ, p.Prime → p ∣ a + b → primeColor p a = primeColor p b) :
    a + b ∣ 2 * Nat.gcd a b := by
  have hg : Nat.gcd a b ≠ 0 := ne_of_gt (Nat.gcd_pos_of_pos_left b ha)
  apply (Nat.factorization_prime_le_iff_dvd (by omega) (mul_ne_zero (by decide) hg)).mp
  intro p hp
  by_cases hpd : p ∣ a + b
  · have h := factorization_add_le_of_primeColor_eq hp ha hb (hc p hp hpd)
    simpa only [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hg,
      Finsupp.add_apply, Nat.factorization_gcd (ne_of_gt ha) (ne_of_gt hb),
      Finsupp.inf_apply, Nat.add_comm] using h
  · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
    exact Nat.zero_le _

/-- Positive integers agreeing at all prime divisors of their sum are equal. -/
theorem eq_of_primeColor_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ p : ℕ, p.Prime → p ∣ a + b → primeColor p a = primeColor p b) :
    a = b := by
  have hd := add_dvd_two_mul_gcd_of_primeColor_eq ha hb hc
  have hle := Nat.le_of_dvd (by positivity : 0 < 2 * Nat.gcd a b) hd
  have hga := Nat.gcd_le_left b ha
  have hgb := Nat.gcd_le_right a hb
  omega

/-- A positive integer's Boolean signature on a finite set of primes. -/
def primeSignature (S : Finset ℕ) (a : ℕ) : S → Bool :=
  fun p ↦ primeColor p a

/-- A finite prime support for the pairwise sums separates positive integers. -/
theorem primeSignature_injective {A S : Finset ℕ}
    (hA : ∀ a ∈ A, 0 < a)
    (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    Function.Injective (fun a : A ↦ primeSignature S a) := by
  intro a b hab
  apply Subtype.ext
  by_contra hne
  apply hne
  apply eq_of_primeColor_eq (hA a a.property) (hA b b.property)
  intro p hp hpd
  have hpS : p ∈ S := hS a a.property b b.property hne
    (hp.mem_primeFactors hpd (by have := hA a a.property; omega))
  exact congrFun hab ⟨p, hpS⟩

/-- Every prime factor of a distinct pair's sum occurs in the sum product. -/
theorem primeFactors_add_subset_sumProduct {A : Finset ℕ} {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    (a + b).primeFactors ⊆ (∏ ⟨x, y⟩ ∈ A.offDiag, (x + y)).primeFactors := by
  apply Nat.primeFactors_mono _ (primeSumProduct_ne_zero A)
  exact Finset.dvd_prod_of_mem (a := (a, b)) (fun q : ℕ × ℕ ↦ q.1 + q.2)
    (Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩)

/-- The finite-prime-support version of the elementary color bound. -/
theorem card_le_two_pow_of_prime_support {A S : Finset ℕ}
    (hA : ∀ a ∈ A, 0 < a)
    (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    A.card ≤ 2 ^ S.card := by
  classical
  have h := Fintype.card_le_of_injective (fun a : A ↦ primeSignature S a)
    (primeSignature_injective hA hS)
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using h

/-- A positive finite set has at most `2 ^ primeSumCount A` elements. -/
theorem card_le_two_pow_primeSumCount_of_pos {A : Finset ℕ}
    (hA : ∀ a ∈ A, 0 < a) :
    A.card ≤ 2 ^ primeSumCount A := by
  apply card_le_two_pow_of_prime_support hA
  intro a ha b hb hne
  exact primeFactors_add_subset_sumProduct ha hb hne

/-- Allowing zero costs at most one additional element. -/
theorem card_le_two_pow_primeSumCount_add_one (A : Finset ℕ) :
    A.card ≤ 2 ^ primeSumCount A + 1 := by
  have hpos : ∀ a ∈ A.erase 0, 0 < a := by
    intro a ha
    have := (Finset.mem_erase.mp ha).1
    omega
  have hbound := card_le_two_pow_primeSumCount_of_pos hpos
  have hcount : primeSumCount (A.erase 0) ≤ primeSumCount A :=
    primeSumCount_mono (Finset.erase_subset 0 A)
  have hpow : 2 ^ primeSumCount (A.erase 0) ≤ 2 ^ primeSumCount A :=
    Nat.pow_le_pow_right (by decide) hcount
  by_cases hzero : 0 ∈ A
  · have hcard := Finset.card_erase_add_one hzero
    omega
  · have herase : A.erase 0 = A := Finset.erase_eq_of_notMem hzero
    rw [herase] at hbound
    omega

end Erdos126Aux

import Submission.Extremal

/-!
# A prime-coloring arithmetic baseline for Erdős Problem 126

A finite set `A` of positive natural numbers satisfies
`A.card ≤ 2 ^ sumPrimeCount A`. For an arbitrary `Finset ℕ`, removing `0` gives
`A.card ≤ 2 ^ sumPrimeCount A + 1`.

For every odd prime, color the prime-free part of a positive integer according to
which half of the nonzero residues it occupies. At `2`, color its odd part by its
residue `1` or `3` modulo `4`. Equal colors exclude opposite unit residues.

To compare `a` and `b`, write `a = x * g` and `b = y * g`, where `g` is their gcd
and `x`, `y` are coprime. If the colors agree at all prime divisors of `a + b`,
then `x + y` has no odd prime divisor and is not divisible by `4`. Thus `x + y`
divides `2`, so `a + b` divides `2 * g`, forcing `a = b`. The resulting map to
Boolean vectors indexed by the primes in the off-diagonal sum product is injective.

The proof uses `Nat.ordCompl_mul`, `Nat.not_dvd_ordCompl`, and the factorization
criterion for divisibility. It does not assume or settle the asymptotic conjecture.
-/

namespace Erdos126

/-- The factor left after removing the full power of `p` from `a`. -/
def primeUnit (p a : ℕ) : ℕ := a / p ^ a.factorization p

lemma primeUnit_mul (p a b : ℕ) :
    primeUnit p (a * b) = primeUnit p a * primeUnit p b :=
  Nat.ordCompl_mul a b p

lemma primeUnit_eq_self {p a : ℕ} (h : ¬ p ∣ a) : primeUnit p a = a := by
  simp [primeUnit, Nat.factorization_eq_zero_of_not_dvd h]

lemma not_dvd_primeUnit {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    ¬ p ∣ primeUnit p a :=
  Nat.not_dvd_ordCompl hp ha

/-- At `2`, use the odd part modulo `4`; at odd primes, use the two halves of the
nonzero residues of the prime-free part. -/
def primeColor (p a : ℕ) : Bool :=
  if p = 2 then decide (primeUnit p a % 4 = 1)
  else decide (2 * (primeUnit p a % p) < p)

lemma not_dvd_add_of_half_color_eq {p u v : ℕ} (hp : 0 < p) (hodd : p % 2 = 1)
    (hu : ¬ p ∣ u) (hv : ¬ p ∣ v)
    (hc : decide (2 * (u % p) < p) = decide (2 * (v % p) < p)) :
    ¬ p ∣ u + v := by
  intro hsum
  have hu0 : u % p ≠ 0 := fun h => hu (Nat.dvd_of_mod_eq_zero h)
  have hv0 : v % p ≠ 0 := fun h => hv (Nat.dvd_of_mod_eq_zero h)
  have hu_lt := Nat.mod_lt u hp
  have hv_lt := Nat.mod_lt v hp
  have hdvd : p ∣ u % p + v % p := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hsum
  have heq : u % p + v % p = p :=
    Nat.eq_of_dvd_of_lt_two_mul (by omega) hdvd (by omega)
  have hc' := decide_eq_decide.mp hc
  omega

lemma not_four_dvd_add_of_color_eq {u v : ℕ} (hu : ¬ 2 ∣ u) (hv : ¬ 2 ∣ v)
    (hc : decide (u % 4 = 1) = decide (v % 4 = 1)) : ¬ 4 ∣ u + v := by
  intro hsum
  have hu0 : u % 2 ≠ 0 := fun h => hu (Nat.dvd_of_mod_eq_zero h)
  have hv0 : v % 2 ≠ 0 := fun h => hv (Nat.dvd_of_mod_eq_zero h)
  have hsum0 := Nat.mod_eq_zero_of_dvd hsum
  have hc' := decide_eq_decide.mp hc
  omega

lemma primeColor_odd_not_dvd_add {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : primeColor p a = primeColor p b) :
    ¬ p ∣ primeUnit p a + primeUnit p b := by
  apply not_dvd_add_of_half_color_eq hp.pos (hp.eq_two_or_odd.resolve_left hp2)
    (not_dvd_primeUnit hp ha) (not_dvd_primeUnit hp hb)
  simpa only [primeColor, if_neg hp2] using hc

lemma primeColor_two_not_four_dvd_add {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : primeColor 2 a = primeColor 2 b) :
    ¬ 4 ∣ primeUnit 2 a + primeUnit 2 b := by
  apply not_four_dvd_add_of_color_eq (not_dvd_primeUnit Nat.prime_two ha)
    (not_dvd_primeUnit Nat.prime_two hb)
  simpa [primeColor] using hc

lemma not_dvd_of_coprime_of_dvd_add {p x y : ℕ} (hp : p.Prime)
    (hxy : x.Coprime y) (hsum : p ∣ x + y) : ¬ p ∣ x ∧ ¬ p ∣ y := by
  constructor
  · intro hx
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hx
      ((Nat.dvd_add_iff_right hx).mpr hsum) hxy
  · intro hy
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt
      ((Nat.dvd_add_iff_left hy).mpr hsum) hy hxy

lemma primeColor_odd_not_dvd_coprime_sum {p g x y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hg : g ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x.Coprime y)
    (hc : primeColor p (x * g) = primeColor p (y * g)) : ¬ p ∣ x + y := by
  intro hsum
  obtain ⟨hpx, hpy⟩ := not_dvd_of_coprime_of_dvd_add hp hxy hsum
  apply primeColor_odd_not_dvd_add hp hp2 (mul_ne_zero hx hg) (mul_ne_zero hy hg) hc
  rw [primeUnit_mul, primeUnit_mul, primeUnit_eq_self hpx, primeUnit_eq_self hpy,
    ← add_mul]
  exact Nat.dvd_mul_right_of_dvd hsum _

lemma primeColor_two_not_four_dvd_coprime_sum {g x y : ℕ}
    (hg : g ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x.Coprime y)
    (hc : primeColor 2 (x * g) = primeColor 2 (y * g)) : ¬ 4 ∣ x + y := by
  intro hsum
  have htwo : 2 ∣ x + y := dvd_trans (by decide : 2 ∣ 4) hsum
  obtain ⟨hpx, hpy⟩ := not_dvd_of_coprime_of_dvd_add Nat.prime_two hxy htwo
  apply primeColor_two_not_four_dvd_add (mul_ne_zero hx hg) (mul_ne_zero hy hg) hc
  rw [primeUnit_mul, primeUnit_mul, primeUnit_eq_self hpx, primeUnit_eq_self hpy,
    ← add_mul]
  exact Nat.dvd_mul_right_of_dvd hsum _

lemma dvd_two_of_no_odd_prime_dvd_of_not_four_dvd {n : ℕ} (hn : n ≠ 0)
    (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ n) (hfour : ¬ 4 ∣ n) : n ∣ 2 := by
  apply (Nat.factorization_prime_le_iff_dvd hn (by decide : 2 ≠ 0)).mp
  intro p hp
  by_cases hp2 : p = 2
  · subst p
    have hlt : ¬ 2 ≤ n.factorization 2 := by
      intro h
      exact hfour ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr h)
    simpa only [Nat.Prime.factorization_self Nat.prime_two] using
      (show n.factorization 2 ≤ 1 by omega)
  · rw [Nat.factorization_eq_zero_of_not_dvd (hodd p hp hp2)]
    exact Nat.zero_le _

/-- If two positive numbers have the same color at every prime dividing their sum,
their sum divides twice their gcd. The proof normalizes by the gcd, excludes all odd
prime divisors of the normalized sum, and excludes divisibility by `4`. -/
theorem add_dvd_two_mul_gcd_of_primeColor_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : ∀ p : ℕ, p.Prime → p ∣ a + b → primeColor p a = primeColor p b) :
    a + b ∣ 2 * a.gcd b := by
  let g := a.gcd b
  have hg : g ≠ 0 := Nat.gcd_ne_zero_left ha
  obtain ⟨x, y, hxy, hax, hby⟩ := Nat.exists_coprime a b
  change a = x * g at hax
  change b = y * g at hby
  have hx : x ≠ 0 := left_ne_zero_of_mul (show x * g ≠ 0 by rwa [← hax])
  have hy : y ≠ 0 := left_ne_zero_of_mul (show y * g ≠ 0 by rwa [← hby])
  have hab : a + b = (x + y) * g := by
    calc
      a + b = x * g + y * g := congrArg₂ (· + ·) hax hby
      _ = (x + y) * g := (add_mul x y g).symm
  have hsum_dvd : x + y ∣ a + b := ⟨g, hab⟩
  have hcolors (p : ℕ) (hp : p.Prime) (hpn : p ∣ x + y) :
      primeColor p (x * g) = primeColor p (y * g) := by
    rw [← hax, ← hby]
    exact hc p hp (hpn.trans hsum_dvd)
  have hquot : x + y ∣ 2 := by
    apply dvd_two_of_no_odd_prime_dvd_of_not_four_dvd (by omega)
    · intro p hp hp2 hpn
      exact primeColor_odd_not_dvd_coprime_sum hp hp2 hg hx hy hxy
        (hcolors p hp hpn) hpn
    · intro hfour
      have htwo : 2 ∣ x + y := dvd_trans (by decide : 2 ∣ 4) hfour
      exact primeColor_two_not_four_dvd_coprime_sum hg hx hy hxy
        (hcolors 2 Nat.prime_two htwo) hfour
  change a + b ∣ 2 * g
  rw [hab]
  exact mul_dvd_mul hquot (dvd_refl g)

/-- Positive natural numbers are distinguished by a color at some prime dividing
their sum. -/
theorem eq_of_primeColor_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ p : ℕ, p.Prime → p ∣ a + b → primeColor p a = primeColor p b) : a = b := by
  have hdvd := add_dvd_two_mul_gcd_of_primeColor_eq ha.ne' hb.ne' hc
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
  have hle := Nat.le_of_dvd (show 0 < 2 * a.gcd b by omega) hdvd
  have hga := Nat.gcd_le_left b ha
  have hgb := Nat.gcd_le_right a hb
  omega

/-- A Boolean coordinate for every prime dividing the off-diagonal sum product. -/
def sumPrimeColoring (A : Finset ℕ) :
    A → ((∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors → Bool) :=
  fun a p => primeColor p a

/-- On a set of positive naturals, the vector of prime colors is injective. -/
theorem sumPrimeColoring_injective (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) :
    Function.Injective (sumPrimeColoring A) := by
  intro a b hc
  apply Subtype.ext
  by_cases hab : (a : ℕ) = (b : ℕ)
  · exact hab
  apply eq_of_primeColor_eq (hA a a.property) (hA b b.property)
  intro p hp hpsum
  have hsum_dvd : (a : ℕ) + (b : ℕ) ∣ ∏ ⟨x, y⟩ ∈ A.offDiag, (x + y) :=
    Finset.dvd_prod_of_mem (fun ⟨x, y⟩ => x + y)
      (show ((a : ℕ), (b : ℕ)) ∈ A.offDiag from
        Finset.mem_offDiag.mpr ⟨a.property, b.property, hab⟩)
  have hpmem : p ∈ (∏ ⟨x, y⟩ ∈ A.offDiag, (x + y)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpsum.trans hsum_dvd, product_ne_zero A⟩
  exact congrFun hc ⟨p, hpmem⟩

/-- Arithmetic baseline: a finite set of positive naturals has at most two to the
power of the number of primes dividing its off-diagonal sum product. -/
theorem card_le_two_pow_sumPrimeCount_of_pos (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) :
    A.card ≤ 2 ^ sumPrimeCount A := by
  classical
  have hcard := Fintype.card_le_of_injective (sumPrimeColoring A)
    (sumPrimeColoring_injective A hA)
  simpa [Fintype.card_fun, sumPrimeCount] using hcard

/-- For arbitrary natural numbers the same bound holds with an additional `1`,
accounting for the possible element `0`. -/
theorem card_le_two_pow_sumPrimeCount_add_one (A : Finset ℕ) :
    A.card ≤ 2 ^ sumPrimeCount A + 1 := by
  have hpos := card_le_two_pow_sumPrimeCount_of_pos (A.erase 0) (by
    intro a ha
    exact Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1)
  have hmono := sumPrimeCount_mono (Finset.erase_subset 0 A)
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hmono
  have hcard : A.card ≤ (A.erase 0).card + 1 := by
    by_cases hz : 0 ∈ A
    · exact le_of_eq (Finset.card_erase_add_one hz).symm
    · rw [Finset.erase_eq_of_notMem hz]
      omega
  omega

end Erdos126

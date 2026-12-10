import FormalConjecturesUtil

/-!
# An elementary prime-support bound for pairwise sums

For a finite set `A` of natural numbers, let `S` be the prime support of the
product of all sums of distinct elements of `A`. This file proves
`A.card ≤ 2 ^ S.card + 1`, and the sharper bound `A.card ≤ 2 ^ S.card` when
all elements of `A` are positive.

For an odd prime `p`, the color of a positive integer records in which half of
the nonzero residues modulo `p` its `p`-free part lies. At `p = 2`, it records
whether its odd part is `1` or `3` modulo `4`. Dividing a pair by its gcd shows
that some prime dividing its sum separates the two colors.
-/

namespace Erdos126PrimeBound

/-- One bit of the color of `a`, indexed by a prime `p`. -/
def primeColor (p a : ℕ) : Bool :=
  if p = 2 then decide (ordCompl[2] a % 4 = 1)
  else decide (2 * (ordCompl[p] a % p) < p)

/-- Opposite nonzero residues have sum exactly the modulus. -/
lemma mod_add_mod_eq {m u v : ℕ} (hadd : m ∣ u + v) (hu : ¬m ∣ u) :
    u % m + v % m = m := by
  have h := Nat.add_mod_add_of_le_add_mod
    (Nat.le_mod_add_mod_of_dvd_add_of_not_dvd hadd hu)
  simpa only [Nat.mod_eq_zero_of_dvd hadd, zero_add] using h.symm

/-- Opposite `p`-free parts give different bits at an odd prime. -/
lemma primeColor_ne_of_odd {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a ≠ 0)
    (hadd : p ∣ ordCompl[p] a + ordCompl[p] b) :
    primeColor p a ≠ primeColor p b := by
  have hsum := mod_add_mod_eq hadd (Nat.not_dvd_ordCompl hp ha)
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  intro hcolor
  simp only [primeColor, if_neg hp2, decide_eq_decide] at hcolor
  omega

/-- Opposite odd parts modulo four give different bits at two. -/
lemma primeColor_ne_of_two {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hadd : 4 ∣ ordCompl[2] a + ordCompl[2] b) :
    primeColor 2 a ≠ primeColor 2 b := by
  have haodd : ordCompl[2] a % 2 ≠ 0 :=
    mt Nat.dvd_iff_mod_eq_zero.mpr (Nat.not_dvd_ordCompl Nat.prime_two ha)
  have hbodd : ordCompl[2] b % 2 ≠ 0 :=
    mt Nat.dvd_iff_mod_eq_zero.mpr (Nat.not_dvd_ordCompl Nat.prime_two hb)
  have hsum := Nat.mod_eq_zero_of_dvd hadd
  intro hcolor
  simp [primeColor] at hcolor
  omega

/-- A prime divisor of the sum of two coprime numbers divides neither summand. -/
lemma not_dvd_of_dvd_add_of_coprime {p x y : ℕ} (hp : p.Prime)
    (hxy : x.Coprime y) (hsum : p ∣ x + y) : ¬p ∣ x ∧ ¬p ∣ y := by
  have hnot : ¬(p ∣ x ∧ p ∣ y) := by
    rintro ⟨hx, hy⟩
    have h := Nat.dvd_gcd hx hy
    rw [hxy.gcd_eq_one] at h
    exact hp.not_dvd_one h
  constructor
  · intro hx
    exact hnot ⟨hx, (Nat.dvd_add_iff_right hx).mpr hsum⟩
  · intro hy
    exact hnot ⟨(Nat.dvd_add_iff_left hy).mpr hsum, hy⟩

/-- For a prime dividing a primitive sum, taking `p`-free parts removes only
    the common factor. -/
lemma ordCompl_mul_add {p g x y : ℕ} (hp : p.Prime) (hxy : x.Coprime y)
    (hsum : p ∣ x + y) :
    ordCompl[p] (g * x) + ordCompl[p] (g * y) = ordCompl[p] g * (x + y) := by
  obtain ⟨hx, hy⟩ := not_dvd_of_dvd_add_of_coprime hp hxy hsum
  have hx' : ordCompl[p] x = x :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd x hp).mpr (Or.inr hx)
  have hy' : ordCompl[p] y = y :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd y hp).mpr (Or.inr hy)
  rw [Nat.ordCompl_mul, Nat.ordCompl_mul, hx', hy', Nat.mul_add]

/-- Every integer at least three has an odd prime divisor or is divisible by four. -/
lemma odd_prime_dvd_or_four_dvd {n : ℕ} (hn : 3 ≤ n) :
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n) ∨ 4 ∣ n := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  by_cases hp2 : p = 2
  · subst p
    obtain ⟨k, rfl⟩ := hpn
    obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    by_cases hq2 : q = 2
    · subst q
      right
      simpa using Nat.mul_dvd_mul_left 2 hqk
    · exact Or.inl ⟨q, hq, hq2, dvd_mul_of_dvd_right hqk 2⟩
  · exact Or.inl ⟨p, hp, hp2, hpn⟩

/-- Distinct positive natural numbers are separated by a color at some prime
    dividing their sum. -/
theorem exists_prime_color_ne {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a + b ∧ primeColor p a ≠ primeColor p b := by
  let g := a.gcd b
  let x := a / g
  let y := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hax : g * x = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hby : g * y = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hx : 0 < x := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
  have hy : 0 < y := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
  have hxy : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg
  have hne : x ≠ y := by
    intro h
    apply hab
    rw [← hax, ← hby, h]
  have hge : 3 ≤ x + y := by omega
  have hsum : a + b = g * (x + y) := by rw [Nat.mul_add, hax, hby]
  rcases odd_prime_dvd_or_four_dvd hge with ⟨p, hp, hp2, hpd⟩ | h4
  · refine ⟨p, hp, ?_, primeColor_ne_of_odd hp hp2 ha.ne' ?_⟩
    · rw [hsum]
      exact dvd_mul_of_dvd_right hpd g
    · rw [← hax, ← hby, ordCompl_mul_add hp hxy hpd]
      exact dvd_mul_of_dvd_right hpd _
  · have h2 : 2 ∣ x + y := (show 2 ∣ 4 by decide).trans h4
    refine ⟨2, Nat.prime_two, ?_, primeColor_ne_of_two ha.ne' hb.ne' ?_⟩
    · rw [hsum]
      exact dvd_mul_of_dvd_right h2 g
    · rw [← hax, ← hby, ordCompl_mul_add Nat.prime_two hxy h2]
      exact dvd_mul_of_dvd_right h4 _

/-- If the prime divisors of pairwise sums of a positive finite set lie in `S`,
    the set injects into the `S`-indexed bit vectors. -/
theorem card_le_two_pow_of_support (A S : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a)
    (hsupport : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      ∀ p : ℕ, p.Prime → p ∣ a + b → p ∈ S) :
    A.card ≤ 2 ^ S.card := by
  classical
  let color : A → (S → Bool) := fun a p => primeColor p a
  have hinj : Function.Injective color := by
    intro a b hcolor
    apply Subtype.ext
    by_contra hab
    obtain ⟨p, hp, hpd, hne⟩ :=
      exists_prime_color_ne (hpos a a.property) (hpos b b.property) hab
    exact hne (congrFun hcolor ⟨p, hsupport a a.property b b.property hab p hp hpd⟩)
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool] using
    Fintype.card_le_of_injective color hinj

/-- The product of sums over ordered pairs of distinct elements. -/
def sumsProduct (A : Finset ℕ) : ℕ := ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)

lemma sumsProduct_pos (A : Finset ℕ) : 0 < sumsProduct A := by
  apply Finset.prod_pos
  rintro ⟨a, b⟩ hp
  have hne : a ≠ b := (Finset.mem_offDiag.mp hp).2.2
  change 0 < a + b
  omega

lemma prime_mem_support {A : Finset ℕ} {a b p : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hp : p.Prime) (hpd : p ∣ a + b) : p ∈ (sumsProduct A).primeFactors := by
  apply hp.mem_primeFactors _ (sumsProduct_pos A).ne'
  exact hpd.trans (Finset.dvd_prod_of_mem (fun ab : ℕ × ℕ => ab.1 + ab.2)
    (show (a, b) ∈ A.offDiag from Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩))

/-- The sharper bound when zero is absent. -/
theorem card_le_two_pow_primeFactors_of_pos (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) :
    A.card ≤ 2 ^ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card := by
  apply card_le_two_pow_of_support A (sumsProduct A).primeFactors hpos
  intro a ha b hb hab p hp hpd
  exact prime_mem_support ha hb hab hp hpd

/-- The elementary prime-support bound, allowing zero in the finite set. -/
theorem card_le_two_pow_primeFactors_add_one (A : Finset ℕ) :
    A.card ≤ 2 ^ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card + 1 := by
  have hbound : (A.erase 0).card ≤ 2 ^ (sumsProduct A).primeFactors.card := by
    apply card_le_two_pow_of_support (A.erase 0) (sumsProduct A).primeFactors
    · intro a ha
      exact Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
    · intro a ha b hb hab p hp hpd
      exact prime_mem_support (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2
        hab hp hpd
  change A.card ≤ 2 ^ (sumsProduct A).primeFactors.card + 1
  by_cases hzero : 0 ∈ A
  · have hcard := Finset.card_erase_add_one hzero
    omega
  · rw [Finset.erase_eq_of_notMem hzero] at hbound
    omega


end Erdos126PrimeBound

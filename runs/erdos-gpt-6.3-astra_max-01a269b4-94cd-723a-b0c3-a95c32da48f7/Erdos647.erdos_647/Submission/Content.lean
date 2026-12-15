import Submission.Exact

/-!
# A single gcd per shift

Use the *whole* part of `z-k` supported on primes up to `2*B`, represented
by a gcd with the period. Only two ranges of the gcd can arise on the
interval `2*(B-1)^2 ≤ z ≤ 2*B^2`, for `k ≤ 3*B`. The periodic test on
arbitrary residues accepts all other gcd values, unlike the test of every
divisor of the gcd.
-/

namespace Erdos647

/-- Pair the divisors in two ranges. -/
theorem tau_bound {m a b : ℕ} (hm : 0 < m) (hu : m ≤ a*b) :
    m.divisors.card ≤ a+b := by
  let f : ℕ → ℕ := (m / ·)
  have hs : m.divisors ⊆ Finset.Icc 1 a ∪ (Finset.Icc 1 b).image f := by
    intro d hd
    have hd' := Nat.dvd_of_mem_divisors hd
    apply Finset.mem_union.mpr
    rcases le_or_gt d a with ha|ha
    · exact .inl (Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd' hm,ha⟩)
    have hb : m/d ≤ b := by
      by_contra! hbad
      have := Nat.mul_le_mul ha hbad
      rw [Nat.mul_div_cancel' hd'] at this
      nlinarith
    exact .inr (Finset.mem_image.mpr ⟨m/d, Finset.mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd') hm,hb⟩, Nat.div_div_self hd' hm.ne'⟩)
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hi : ((Finset.Icc 1 b).image f).card ≤ (Finset.Icc 1 b).card := Finset.card_image_le
  rw [Nat.card_Icc] at hc hi
  omega

namespace Content

/-- All moduli considered here divide this period. -/
def period (B : ℕ) : ℕ := (moduli B).lcm id

/-- Gcd of `z-k` with the period, using subtraction modulo the period. -/
def part (B z k : ℕ) : ℕ := (z + k * (period B - 1)).gcd (period B)

def charge (B q : ℕ) : ℕ :=
  if q ≤ B then 2*q.divisors.card
  else if 2*B^2 ≤ q + 7*B ∧ q ≤ 2*B^2 then q.divisors.card else 0

def Good (B z : ℕ) : Prop :=
  ∀ k ∈ Finset.Icc 1 (3*B), charge B (part B z k) ≤ k+2

variable {B z z' k m : ℕ}

theorem congr (he : z ≡ z' [MOD period B]) : part B z k = part B z' k :=
  (he.add_right _).gcd_eq

theorem Good.of_modEq (h : Good B z) (he : z ≡ z' [MOD period B]) : Good B z' := by
  intro k hk
  rw [← congr he]
  exact h k hk

theorem part_eq (hk : k ≤ z) : part B z k = (z-k).gcd (period B) := by
  have hp : 1 ≤ period B := Nat.pos_of_ne_zero (Avoids.period_ne_zero B)
  have he : z + k*(period B - 1) = z-k+k*period B := by
    rw [← Nat.sub_add_cancel hk, add_assoc, ← mul_one k] -- regroup the `k` terms
    simp only [mul_one, Nat.add_sub_cancel]
    rw [Nat.mul_sub_left_distrib, mul_one]
    have := Nat.mul_le_mul_left k hp
    omega
  rw [part,he,Nat.gcd_add_mul_right_left]

/-- In the allowed range a large prime factor, if present, is simple
and unique. Otherwise the gcd is the whole number. -/
theorem recover (hl : B^2 < m) (hu : m ≤ 2*B^2) (hw : 2*B^2 ≤ m + 7*B) :
    charge B (m.gcd (period B)) = m.divisors.card := by
  have hm : 0 < m := by omega
  by_cases hs : ∀ p ∈ m.primeFactors, p ≤ 2*B
  · have hd : m ∈ moduli B := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm,hu⟩,hs⟩
    have hv : m ∣ period B := Finset.dvd_lcm (f := id) hd
    rw [Nat.gcd_eq_left hv, charge, if_neg (show ¬m ≤ B by nlinarith), if_pos ⟨hw,hu⟩]
  push Not at hs
  obtain ⟨p,hp,hpB⟩ := hs
  obtain ⟨hpr,⟨d,he⟩,_⟩ := Nat.mem_primeFactors.mp hp
  have hdm : d ∣ m := by rw [he]; exact dvd_mul_left ..
  have hdp := Nat.pos_of_dvd_of_pos hdm hm
  have hdB : d ≤ B := by
    by_contra! hh
    have := Nat.mul_le_mul hpB hh
    nlinarith
  have hd : d ∈ moduli B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdp, (Nat.le_of_dvd hm hdm).trans hu⟩,?_⟩
    intro q hq
    exact (Nat.le_of_dvd hdp (Nat.mem_primeFactors.mp hq).2.1).trans (by omega)
  have hcop := hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hdp (by omega))
  have hcop' : p.Coprime (period B) := hpr.coprime_iff_not_dvd.mpr fun hv ↦
    hpB.not_ge (Avoids.prime_le hpr hv)
  have hpc : p.divisors.card = 2 := by
    simpa using congrArg Finset.card (Nat.divisors_prime_pow hpr 1)
  have hv : d ∣ period B := Finset.dvd_lcm (f := id) hd
  rw [he,hcop'.gcd_mul_left_cancel,Nat.gcd_eq_left hv,charge,if_pos hdB,
    hcop.card_divisors_mul,hpc]

theorem good_iff (hB : 7 ≤ B) (hl : 2*(B-1)^2 ≤ z) (hu : z ≤ 2*B^2) :
    Good B z ↔ Fits z := by
  have hw : 2*B^2 + 2 ≤ z + 4*B := by
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B ≠ 0)
    subst B
    simp only [Nat.succ_sub_one] at hl
    nlinarith
  have hr : B^2+3*B < z := by nlinarith [Nat.mul_le_mul_left B hB]
  have he : ∀ k ∈ Finset.Icc 1 (3*B), charge B (part B z k) = (z-k).divisors.card := by
    intro k hk
    obtain ⟨_,hku⟩ := Finset.mem_Icc.mp hk
    rw [part_eq (by omega : k ≤ z)]
    exact recover (by omega) (by omega) (by omega)
  constructor
  · intro h k hk hlt
    rcases le_or_gt k (3*B) with hb|hb
    · have hk' := Finset.mem_Icc.mpr (show 1 ≤ k ∧ k ≤ 3*B from ⟨hk,hb⟩)
      rw [← he k hk']
      exact h k hk'
    have ht := tau_bound (Nat.sub_pos_of_lt hlt) (show z-k ≤ B*(2*B) by nlinarith [Nat.sub_le z k])
    omega
  · intro h k hk
    rw [he k hk]
    obtain ⟨hkp,hku⟩ := Finset.mem_Icc.mp hk
    exact h k hkp (by omega)

open ArithmeticFunction.sigma

theorem reduction : (∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2) ↔
    ∃ B ≥ 7, ∃ z ∈ Finset.Icc (2*(B-1)^2) (2*B^2), Good B z := by
  constructor
  · rintro ⟨n,hn,h⟩
    have hf := (fits_iff (by omega : 0 < n)).mpr h
    have hl := Fits.Sieve.lower hf hn
    let b := (n/2).sqrt
    have hb : 6 ≤ b := Nat.le_sqrt'.mpr (by norm_num; omega)
    have hb1 : b^2 ≤ n/2 := Nat.sqrt_le' (n/2)
    have hb2 : n/2 < (b+1)^2 := Nat.lt_succ_sqrt' (n/2)
    have h1 : 2*((b+1)-1)^2 ≤ n := by rw [Nat.add_sub_cancel]; omega
    have h2 : n ≤ 2*(b+1)^2 := by omega
    exact ⟨b+1,by omega,n,Finset.mem_Icc.mpr ⟨h1,h2⟩,(good_iff (by omega) h1 h2).mpr hf⟩
  · rintro ⟨B,hB,z,hz,h⟩
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hz
    have hlt : 24 < z := by nlinarith [show 6 ≤ B-1 by omega]
    exact ⟨z,hlt,(fits_iff (by omega : 0 < z)).mp ((good_iff hB hl hu).mp h)⟩

end Content
end Erdos647

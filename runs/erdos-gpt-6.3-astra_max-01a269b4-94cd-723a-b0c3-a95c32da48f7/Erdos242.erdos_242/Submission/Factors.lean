import Submission.Divisors

/-!
# Restrictions on the prime factors of thirteen shifts

For the small shifts below, a nonresidue prime divisor of either `p+n` or
`n*p+1` yields a solution. The extra congruence in `of_shift` or `of_dual_shift`
is achieved by multiplying the divisor by one of 1, 2, 3, 4, 8.
-/

open scoped NumberTheorySymbols

namespace Erdos242.Sol

variable {p q n : ℕ}

def SmallShift (n : ℕ) : Prop :=
  n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 7 ∨ n = 8 ∨ n = 15

private theorem reciprocity_neg (hq : Odd q) (hn : n % 4 = 3) :
    J(-(n : ℤ) | q) = J((q : ℤ) | n) := by
  rw [jacobiSym.neg _ hq]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hq) with h|h
  · rw [ZMod.χ₄_nat_one_mod_four h, one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) h]
  · rw [ZMod.χ₄_nat_three_mod_four h, jacobiSym.quadratic_reciprocity_three_mod_four hn h]
    ring

private theorem multiplier (hq : Odd q) (hn : SmallShift n)
    (hs : J(-(n : ℤ) | q) = -1) :
    ∃ r : ℕ, (r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8) ∧ r ∣ n+1 ∧ n ∣ q*r+1 := by
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1, by decide, by decide, one_dvd _⟩
  · exact ⟨1, by decide, by decide, by have := Nat.odd_iff.mp hq; omega⟩
  · rw [reciprocity_neg hq (by decide), jacobiSym.mod_left, ← Int.natCast_emod] at hs
    have h : q % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases t : q % 3 <;> norm_num [t] at hs
    · exact ⟨1, by decide, by decide, by omega⟩
  · have h4 : q % 4 = 3 := by
      rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hq) with h|h
      · norm_num at hs
        rw [jacobiSym.neg _ hq, ZMod.χ₄_nat_one_mod_four h, one_mul,
          show (4 : ℤ) = 2 * 2 by norm_num, jacobiSym.mul_left] at hs
        exact False.elim ((by norm_num : ¬ (0:ℤ) ≤ -1) (hs ▸ mul_self_nonneg _))
      · exact h
    exact ⟨1, by decide, by decide, by omega⟩
  · rw [reciprocity_neg hq (by decide), jacobiSym.mod_left, ← Int.natCast_emod] at hs
    have h : q % 7 < 7 := Nat.mod_lt _ (by decide)
    interval_cases t : q % 7 <;> norm_num [t] at hs
    · exact ⟨2, by decide, by decide, by omega⟩
    · exact ⟨4, by decide, by decide, by omega⟩
    · exact ⟨1, by decide, by decide, by omega⟩
  · have h8 : q % 8 = 5 ∨ q % 8 = 7 := by
      have ho := Nat.odd_iff.mp hq
      rw [Nat.cast_ofNat, show (-8 : ℤ) = -2 * (2 * 2) by norm_num,
        jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_two hq,
        ZMod.χ₈'_nat_eq_if_mod_eight] at hs
      have hh := mul_self_nonneg J(2 | q)
      split_ifs at hs <;> simp only [one_mul, zero_mul, neg_one_mul] at hs <;> omega
    rcases h8 with h|h
    · exact ⟨3, by decide, by decide, by omega⟩
    · exact ⟨1, by decide, by decide, by omega⟩
  · rw [reciprocity_neg hq (by decide), jacobiSym.mod_left, ← Int.natCast_emod] at hs
    have h : q % 15 < 15 := Nat.mod_lt _ (by decide)
    interval_cases t : q % 15 <;> norm_num [t] at hs
    · exact ⟨2, by decide, by decide, by omega⟩
    · exact ⟨4, by decide, by decide, by omega⟩
    · exact ⟨8, by decide, by decide, by omega⟩
    · exact ⟨1, by decide, by decide, by omega⟩

private theorem shifted_symbol (h : J((p : ℤ) | q) = -1)
    (hd : q ∣ p+n ∨ q ∣ n*p+1) : J(-(n : ℤ) | q) = -1 := by
  rcases hd with hd|hd
  · rw [← h]
    apply jacobiSym.mod_left'
    change -(n : ℤ) ≡ p [ZMOD (q : ℤ)]
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add]
    exact_mod_cast hd
  · have hh : J(-(n : ℤ)*p | q) = J(1 | q) := by
      apply jacobiSym.mod_left'
      change -(n : ℤ)*p ≡ 1 [ZMOD (q : ℤ)]
      apply Int.modEq_iff_dvd.mpr
      rw [show 1 - -(n : ℤ)*p = n*p+1 by ring]
      exact_mod_cast hd
    rw [jacobiSym.mul_left, h, jacobiSym.one_left] at hh
    omega

private theorem aux_symbol (hp24 : p % 24 = 1) {r : ℕ}
    (hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8) : J((r : ℤ) | p) = 1 := by
  have h₂ : J(2 | p) = 1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have h₃ : J(((3 : ℕ) : ℤ) | p) = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (by norm_num) (by omega : p % 4 = 1),
      jacobiSym.mod_left, ← Int.natCast_emod, show p % 3 = 1 by omega]
    norm_num
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · rw [Nat.cast_one, jacobiSym.one_left]
  · exact h₂
  · exact h₃
  · rw [Nat.cast_ofNat, show (4:ℤ) = 2*2 by decide, jacobiSym.mul_left, h₂, one_mul]
  · rw [Nat.cast_ofNat, show (8:ℤ) = 2*(2*2) by decide, jacobiSym.mul_left,
      jacobiSym.mul_left, h₂, one_mul, one_mul]

/-- A prime nonresidue dividing any of the thirteen shifted values suffices. -/
theorem of_factor (hp : p.Prime) (hp24 : p % 24 = 1) (hn : SmallShift n)
    (hq : q.Prime) (hd : q ∣ p+n ∨ q ∣ n*p+1) (hj : J((q : ℤ) | p) = -1) : Sol p := by
  have ho : Odd q := Nat.odd_iff.mpr <| hq.eq_two_or_odd.resolve_left (fun h ↦ by
    have h' := aux_symbol hp24 (r := q) (by simp [h]); omega)
  have hpq := hj
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho (by omega : p % 4 = 1)] at hpq
  obtain ⟨r,hr,hdr,hnr⟩ := multiplier ho hn (shifted_symbol hpq hd)
  have hcop : q.Coprime r := by
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    have h₂ : ¬q ∣ 2 := by
      intro h'
      have ht : q ≤ 2 := Nat.le_of_dvd (by decide) h'
      have := hq.two_le
      have h'' := aux_symbol hp24 (r := q) (by omega)
      omega
    have h₃ : ¬q ∣ 3 := by
      intro h'
      have ht : q ≤ 3 := Nat.le_of_dvd (by decide) h'
      have := hq.two_le
      have h'' := aux_symbol hp24 (r := q) (by omega)
      omega
    have ht : q ∣ 2*2*2*3 := h.trans (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
    simp only [hq.dvd_mul, h₂, h₃, or_self] at ht
  have hsym : J(((q*r:ℕ):ℤ) | p) = -1 := by
    rw [Nat.cast_mul, jacobiSym.mul_left, aux_symbol hp24 hr, hj, mul_one]
  have hd24 : r ∣ 24 := by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
  have hm : 24 ∣ p-1 := by omega
  have ha := hd24.trans hm
  rcases hd with hd|hd
  · apply of_shift hp (by omega) (hcop.mul_dvd_of_dvd_of_dvd hd _) hnr hsym
    rw [show p+n = p-1+(n+1) by omega]
    exact Nat.dvd_add ha hdr
  · apply of_dual_shift hp (by omega) (hcop.mul_dvd_of_dvd_of_dvd hd _) hnr hsym
    rw [show n*p+1 = n*(p-1)+(n+1) by
      rw [Nat.mul_sub, mul_one]
      have := Nat.mul_le_mul_left n (show 1 ≤ p by omega)
      omega]
    exact Nat.dvd_add (dvd_mul_of_dvd_right ha n) hdr

/-- No tested shift has a nonresidue prime factor. -/
def Passes (p : ℕ) : Prop :=
  ∀ n q : ℕ, SmallShift n → q.Prime → (q ∣ p+n ∨ q ∣ n*p+1) → J((q : ℤ) | p) ≠ -1

/-- Exact reduction after all thirteen shifted factor tests. -/
theorem criterion_factors : (∀ n : ℕ, 2 < n → Sol n) ↔
    (∀ p : ℕ, p.Prime → Remaining p → Passes p → Hit p) := by
  rw [criterion]
  constructor
  · exact fun h p hp hr _ ↦ h p hp hr
  intro h p hp hr
  by_cases ht : Passes p
  · exact h p hp hr ht
  have hp4 : 4 < p := by have := hp.two_le; unfold Remaining at hr; omega
  have hp24 : p % 24 = 1 := by unfold Remaining at hr; omega
  unfold Passes at ht
  push Not at ht
  obtain ⟨n,q,hn,hq,hd,hj⟩ := ht
  exact (iff_hit hp hp4).mp (of_factor hp hp24 hn hq hd hj)

set_option maxHeartbeats 1800000 in
/-- The factor restrictions by themselves do not eliminate all prime cases.
This prime survives them, but has a certificate at the shift `4*x-p = 11`. -/
theorem surviving_prime : Nat.Prime 83449 ∧ Remaining 83449 ∧ Passes 83449 ∧ Hit 83449 := by
  refine ⟨by norm_num, by unfold Remaining; decide, ?_, ?_⟩
  · intro n q hn hq hd
    have h : q ∣ 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 3 * 3 * 5 * 5 * 7 * 11 * 17 * 31 * 163 * 281 * 541 * 617 * 673 * 1669 * 3319 * 4909 * 8941 * 10433 * 27817 * 74177 * 55633 * 156467 := by
      rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hd with hd|hd <;>
        exact hd.trans (by decide)
    simp only [hq.dvd_mul, or_assoc] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 7 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 11 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 17 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 31 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 163 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 281 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 541 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 617 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 673 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 1669 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3319 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 4909 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 8941 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 10433 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 27817 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 74177 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 55633 by norm_num)).mp h
      subst q; norm_num
    · have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 156467 by norm_num)).mp h
      subst q; norm_num
  · exact ⟨20865, by decide, by decide, 39, by decide, by decide, by decide⟩

/-- For an arbitrary shift congruent to three modulo four, an odd divisor
congruent to minus one modulo the shift needs no separate character test. -/
theorem of_odd_shift (hp : p.Prime) (hp8 : p % 8 = 1) (hn : n % 4 = 3)
    (ho : Odd q) (hc : n ∣ q+1) (hd : q ∣ p+n ∨ q ∣ n*p+1) : Sol p := by
  have hj : J(-(n : ℤ) | q) = -1 := by
    rw [reciprocity_neg ho hn]
    have h : J((q : ℤ) | n) = J(-1 | n) := by
      apply jacobiSym.mod_left'
      change (q : ℤ) ≡ -1 [ZMOD (n : ℤ)]
      apply Int.modEq_iff_dvd.mpr
      rw [show -1 - (q : ℤ) = -(q + 1 : ℤ) by ring, dvd_neg]
      exact_mod_cast hc
    rw [h, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_three_mod_four hn]
  have hqp : J((q : ℤ) | p) = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho (by omega : p % 4 = 1)]
    rcases hd with hd|hd
    · rw [← hj]
      apply jacobiSym.mod_left'
      change (p : ℤ) ≡ -(n : ℤ) [ZMOD (q : ℤ)]
      apply Int.modEq_iff_dvd.mpr
      rw [show -(n : ℤ) - p = -((p : ℤ) + n) by ring, dvd_neg]
      exact_mod_cast hd
    · have hh : J(-(n : ℤ)*p | q) = J(1 | q) := by
        apply jacobiSym.mod_left'
        change -(n : ℤ)*p ≡ 1 [ZMOD (q : ℤ)]
        apply Int.modEq_iff_dvd.mpr
        rw [show 1 - -(n : ℤ)*p = n*p+1 by ring]
        exact_mod_cast hd
      rw [jacobiSym.mul_left, hj, jacobiSym.one_left] at hh
      omega
  exact hd.elim (fun h ↦ of_shift hp hp8 h hc hqp) (fun h ↦ of_dual_shift hp hp8 h hc hqp)

end Erdos242.Sol

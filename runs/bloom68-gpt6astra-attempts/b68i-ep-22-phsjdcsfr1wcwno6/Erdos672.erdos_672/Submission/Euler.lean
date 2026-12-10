import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Euler's four-term square-product obstruction

An elementary infinite descent for two right triangles with one pair of legs
in ratio two. The descent is based on the argument in Alf van der Poorten,
*Fermat's Four Squares Theorem*, arXiv:0712.3850.

This file is independent of `Submission` and proves only the square-exponent,
four-term base case, not the general Erdős problem.
-/

namespace EulerFour

/-- The two sums arising in the descent are coprime. The only potential
common prime factors are 2 and 3, and both are excluded. -/
lemma coprime_sums {a d : ℤ} (h : IsCoprime a d) (hd : d % 2 = 1) :
    IsCoprime (4 * a ^ 2 + d ^ 2) (16 * a ^ 2 + d ^ 2) := by
  have hA : IsCoprime (4 * a ^ 2 + d ^ 2) a := by
    convert (h.symm.pow_left (m := 2)).add_mul_left_left (4 * a) using 1 <;> first | ring | rfl
  have h2 : IsCoprime (4 * a ^ 2 + d ^ 2) 2 := by
    apply Int.isCoprime_two_right.mpr
    rw [Int.odd_iff]
    simp [Int.add_emod, Int.mul_emod, sq, hd]
  have h3 : IsCoprime (4 * a ^ 2 + d ^ 2) 3 := by
    apply IsCoprime.symm
    apply (Prime.coprime_iff_not_dvd (Int.prime_iff_natAbs_prime.mpr Nat.prime_three : Prime (3 : ℤ))).mpr
    intro hh
    have hm := Int.emod_eq_zero_of_dvd hh
    have ha3 : 0 ≤ a % 3 := Int.emod_nonneg _ (by norm_num)
    have ha3' : a % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
    have hd3 : 0 ≤ d % 3 := Int.emod_nonneg _ (by norm_num)
    have hd3' : d % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
    have hboth : a % 3 = 0 ∧ d % 3 = 0 := by
      interval_cases ha : a % 3 <;> interval_cases hd' : d % 3 <;>
        first | omega | norm_num [sq, Int.add_emod, Int.mul_emod, ha, hd'] at hm
    have hu := h.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hboth.1)
      (Int.dvd_of_emod_eq_zero hboth.2)
    norm_num [Int.isUnit_iff] at hu
  have h12 : IsCoprime (4 * a ^ 2 + d ^ 2) (12 : ℤ) := by
    convert (h2.mul_right h2).mul_right h3 using 1
    norm_num
  convert (h12.mul_right (hA.pow_right (n := 2))).add_mul_right_right 1 using 1 <;> first | ring | rfl

/-- Equal reduced fractions with square numerators give the exact squares
needed for the next descent step. -/
lemma squares_of_cross {b c A B : ℤ} (hbc : IsCoprime b c) (hAB : IsCoprime A B)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (he : b ^ 2 * A = c ^ 2 * B) :
    A = c ^ 2 ∧ B = b ^ 2 := by
  have hAc : A ∣ c ^ 2 := hAB.dvd_of_dvd_mul_right (by
    rw [← he]
    exact dvd_mul_left _ _)
  have hcA : c ^ 2 ∣ A := hbc.symm.pow.dvd_of_dvd_mul_left (by
    rw [he]
    exact dvd_mul_right _ _)
  have hBb : B ∣ b ^ 2 := hAB.symm.dvd_of_dvd_mul_right (by
    rw [he]
    exact dvd_mul_left _ _)
  have hbB : b ^ 2 ∣ B := hbc.pow.dvd_of_dvd_mul_left (by
    rw [← he]
    exact dvd_mul_right _ _)
  exact ⟨Int.dvd_antisymm hA (sq_nonneg _) hAc hcA,
    Int.dvd_antisymm hB (sq_nonneg _) hBb hbB⟩

/-- Orient the parameters of a primitive right triangle so that the even
parameter comes first. Squaring its odd-leg equation avoids a sign choice. -/
lemma even_param {d a z : ℤ} (ha : 0 < a) (hd : d % 2 = 1)
    (hcop : IsCoprime d a) (he : d ^ 2 + 4 * a ^ 2 = z ^ 2) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ IsCoprime (2 * u) v ∧ v % 2 = 1 ∧
      a = 2 * u * v ∧ d ^ 2 = (4 * u ^ 2 - v ^ 2) ^ 2 := by
  have hcop2 : IsCoprime d (2 * a) :=
    (Int.isCoprime_two_right.mpr (Int.odd_iff.mpr hd)).mul_right hcop
  have ht : PythagoreanTriple d (2 * a) |z| := by
    dsimp [PythagoreanTriple]
    nlinarith [sq_abs z]
  have hz : 0 < |z| := by
    have : z ≠ 0 := by intro hz; subst z; nlinarith [sq_nonneg d]
    exact abs_pos.mpr this
  obtain ⟨m, n, hdmn, hamn, _, hmn, hpar, hm⟩ :=
    ht.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hcop2) hd hz
  have hmpos : 0 < m := by
    have : m ≠ 0 := by intro hh; subst m; simp at hamn; omega
    omega
  have hnpos : 0 < n := by
    have : 0 < m * n := by linarith
    exact (mul_pos_iff_of_pos_left hmpos).mp this
  have hmn' : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hmn
  rcases hpar with ⟨hm2, hn2⟩ | ⟨hm2, hn2⟩
  · obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero hm2
    refine ⟨u, n, by omega, hnpos, ?_, hn2, ?_, ?_⟩
    · simpa [hu] using hmn'
    · nlinarith [hamn]
    · rw [hdmn, hu]
      ring
  · obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero hn2
    refine ⟨u, m, by omega, hmpos, ?_, hm2, ?_, ?_⟩
    · simpa [hu] using hmn'.symm
    · nlinarith [hamn]
    · rw [hdmn, hu]
      ring

/-- An odd integer has square congruent to one modulo four. -/
lemma odd_sq_mod_four {v : ℤ} (hv : v % 2 = 1) : v ^ 2 % 4 = 1 := by
  have h : v % 4 = 1 ∨ v % 4 = 3 := by omega
  rcases h with h | h <;> norm_num [sq, Int.mul_emod, h]

/-- Both differences are 3 modulo 4, so equality of their squares cannot
come from opposite signs. -/
lemma align_signs {u v U V : ℤ} (hv : v % 2 = 1) (hV : V % 2 = 1)
    (he : (4 * u ^ 2 - v ^ 2) ^ 2 = (4 * U ^ 2 - V ^ 2) ^ 2) :
    4 * u ^ 2 - v ^ 2 = 4 * U ^ 2 - V ^ 2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact h
  · have h1 : (4 * u ^ 2 - v ^ 2) % 4 = 3 := by
      simp [Int.sub_emod, odd_sq_mod_four hv]
    have h2 : (4 * U ^ 2 - V ^ 2) % 4 = 3 := by
      simp [Int.sub_emod, odd_sq_mod_four hV]
    have hh : (4 * u ^ 2 - v ^ 2 + (4 * U ^ 2 - V ^ 2)) % 4 = 0 := by
      rw [show 4 * u ^ 2 - v ^ 2 + (4 * U ^ 2 - V ^ 2) = 0 by linarith]
      norm_num
    simp [Int.add_emod, h1, h2] at hh

/-- Euler's descent for two primitive right triangles with the same odd leg.
The induction parameter is half the shorter even leg. -/
theorem no_odd_pair (a : ℕ) :
    ∀ d z w : ℤ, 0 < a → d % 2 = 1 → IsCoprime d (a : ℤ) →
      d ^ 2 + 4 * (a : ℤ) ^ 2 = z ^ 2 →
      d ^ 2 + 16 * (a : ℤ) ^ 2 = w ^ 2 → False := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro d z w ha hd hcop hz hw
    have haI : (0 : ℤ) < a := by exact_mod_cast ha
    obtain ⟨u, v, hu0, hv0, huv, hv2, ha1, hd1⟩ := even_param haI hd hcop hz
    have hcop2 : IsCoprime d (2 * (a : ℤ)) :=
      (Int.isCoprime_two_right.mpr (Int.odd_iff.mpr hd)).mul_right hcop
    have hw' : d ^ 2 + 4 * (2 * (a : ℤ)) ^ 2 = w ^ 2 := by nlinarith [hw]
    obtain ⟨U, V, hU0, hV0, hUV, hV2, ha2, hd2⟩ :=
      even_param (by positivity : (0 : ℤ) < 2 * a) hd hcop2 hw'
    have ha2' : (a : ℤ) = U * V := by linarith
    have hae : (a : ℤ) % 2 = 0 := by
      rw [ha1]
      simp [Int.mul_emod]
    have hUe : U % 2 = 0 := by
      have hh := congrArg (fun t : ℤ => t % 2) ha2'
      simpa [Int.mul_emod, hae, hV2] using hh.symm
    obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hUe
    have ht0 : 0 < t := by omega
    have hut : u * v = t * V := by
      rw [ht] at ha2'
      nlinarith [ha1]
    obtain ⟨g, b, c, hg0, hbc, hu, htc⟩ :=
      Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left t (ne_of_gt hu0))
    have hgI : (0 : ℤ) < g := by exact_mod_cast hg0
    have hb0 : 0 < b := (mul_pos_iff_of_pos_right hgI).mp (hu ▸ hu0)
    have hc0 : 0 < c := (mul_pos_iff_of_pos_right hgI).mp (htc ▸ ht0)
    have hbc' : IsCoprime b c := Int.isCoprime_iff_gcd_eq_one.mpr hbc
    have hcross : b * v = c * V := by
      apply (mul_left_inj' (ne_of_gt hgI)).mp
      rw [hu, htc] at hut
      linear_combination hut
    have hcv : c ∣ v := hbc'.symm.dvd_of_dvd_mul_left (by
      rw [hcross]
      exact dvd_mul_right _ _)
    obtain ⟨e, he⟩ := hcv
    have he0 : 0 < e := (mul_pos_iff_of_pos_left hc0).mp (he ▸ hv0)
    have hVe : V = b * e := by
      apply (mul_left_inj' (ne_of_gt hc0)).mp
      rw [he] at hcross
      linear_combination -hcross
    have he2 : e % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one e with he2 | he2
      · have hh := congrArg (fun t : ℤ => t % 2) he
        simp [Int.mul_emod, he2, hv2] at hh
      · exact he2
    have hge : IsCoprime (g : ℤ) e := by
      rw [hu, he] at huv
      exact huv.of_mul_left_right.of_mul_left_right.of_mul_right_right
    have hsign := align_signs hv2 hV2 (hd1.symm.trans hd2)
    rw [ht, hu, htc, he, hVe] at hsign
    have hnew : b ^ 2 * (4 * (g : ℤ) ^ 2 + e ^ 2) =
        c ^ 2 * (16 * (g : ℤ) ^ 2 + e ^ 2) := by
      linear_combination hsign
    obtain ⟨hnew1, hnew2⟩ := squares_of_cross hbc' (coprime_sums hge he2)
      (by positivity) (by positivity) hnew
    have hgu : (g : ℤ) ≤ u := by
      rw [hu]
      nlinarith only [mul_nonneg (show 0 ≤ b - 1 by omega) (le_of_lt hgI)]
    have hua : u < (a : ℤ) := by
      nlinarith only [ha1, hu0, mul_nonneg (le_of_lt hu0) (show 0 ≤ v - 1 by omega)]
    have hga : g < a := by exact_mod_cast hgu.trans_lt hua
    exact ih g hga e c b hg0 he2 hge.symm (by linarith only [hnew1]) (by linarith only [hnew2])

/-- Convert an odd-leg solution to the normalization used by the descent. -/
lemma no_pair_odd {x y z w : ℤ} (hy : 0 < y) (hx : x % 2 = 1)
    (hcop : IsCoprime x y) (hz : x ^ 2 + y ^ 2 = z ^ 2)
    (hw : x ^ 2 + 4 * y ^ 2 = w ^ 2) : False := by
  have ht : PythagoreanTriple x y z := by simpa only [PythagoreanTriple, sq] using hz
  have hy2 : y % 2 = 0 := by
    rcases ht.even_odd_of_coprime (Int.isCoprime_iff_gcd_eq_one.mp hcop) with h | h
    · omega
    · exact h.2
  obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hy2
  have ha0 : 0 < a := by omega
  have haabs : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha0.le
  apply no_odd_pair a.natAbs x z w (Int.natAbs_pos.mpr (ne_of_gt ha0)) hx
  · rw [haabs]
    apply hcop.of_isCoprime_of_dvd_right
    rw [ha]
    exact dvd_mul_left _ _
  · rw [haabs]
    rw [ha] at hz
    nlinarith only [hz]
  · rw [haabs]
    rw [ha] at hw
    nlinarith only [hw]

/-- In a primitive solution either the common leg is odd, or exchanging the
legs and halving the even one puts us in that case. -/
lemma no_pair_coprime {x y z w : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hcop : IsCoprime x y) (hz : x ^ 2 + y ^ 2 = z ^ 2)
    (hw : x ^ 2 + 4 * y ^ 2 = w ^ 2) : False := by
  have ht : PythagoreanTriple x y z := by simpa only [PythagoreanTriple, sq] using hz
  rcases ht.even_odd_of_coprime (Int.isCoprime_iff_gcd_eq_one.mp hcop) with h | h
  · obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero h.1
    have ha0 : 0 < a := by omega
    have hwa : (2 : ℤ) ∣ w := Int.Prime.dvd_pow' Nat.prime_two (by
      rw [← hw, ha]
      exact ⟨2 * (a ^ 2 + y ^ 2), by ring⟩)
    obtain ⟨b, hb⟩ := hwa
    apply no_pair_odd (x := y) (y := a) (z := b) (w := z) ha0 h.2
    · apply hcop.symm.of_isCoprime_of_dvd_right
      rw [ha]
      exact dvd_mul_left _ _
    · rw [ha, hb] at hw
      nlinarith only [hw]
    · rw [ha] at hz
      nlinarith only [hz]
  · exact no_pair_odd hy h.1 hcop hz hw

/-- Remove the common divisor; it divides both hypotenuses as well. -/
lemma no_pair_pos {x y z w : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hz : x ^ 2 + y ^ 2 = z ^ 2) (hw : x ^ 2 + 4 * y ^ 2 = w ^ 2) : False := by
  obtain ⟨g, u, v, hg0, huv, hu, hv⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left y (ne_of_gt hx))
  have hgI : (0 : ℤ) < g := by exact_mod_cast hg0
  have hu0 : 0 < u := (mul_pos_iff_of_pos_right hgI).mp (hu ▸ hx)
  have hv0 : 0 < v := (mul_pos_iff_of_pos_right hgI).mp (hv ▸ hy)
  have hgz : (g : ℤ) ∣ z := (Int.pow_dvd_pow_iff two_ne_zero).mp (by
    rw [← hz, hu, hv]
    exact ⟨u ^ 2 + v ^ 2, by ring⟩)
  have hgw : (g : ℤ) ∣ w := (Int.pow_dvd_pow_iff two_ne_zero).mp (by
    rw [← hw, hu, hv]
    exact ⟨u ^ 2 + 4 * v ^ 2, by ring⟩)
  obtain ⟨z₀, hz₀⟩ := hgz
  obtain ⟨w₀, hw₀⟩ := hgw
  apply no_pair_coprime (z := z₀) (w := w₀) hu0 hv0
    (Int.isCoprime_iff_gcd_eq_one.mpr huv)
  · apply (mul_left_inj' (pow_ne_zero 2 (ne_of_gt hgI))).mp
    rw [hu, hv, hz₀] at hz
    linear_combination hz
  · apply (mul_left_inj' (pow_ne_zero 2 (ne_of_gt hgI))).mp
    rw [hu, hv, hw₀] at hw
    linear_combination hw

/-- The integer form of Euler's simultaneous-right-triangle obstruction. -/
theorem no_simultaneous_squares {x y z w : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ¬ (x ^ 2 + y ^ 2 = z ^ 2 ∧ x ^ 2 + 4 * y ^ 2 = w ^ 2) := by
  rintro ⟨hz, hw⟩
  apply no_pair_pos (x := |x|) (y := |y|) (z := z) (w := w)
    (abs_pos.mpr hx) (abs_pos.mpr hy)
  · simpa only [sq_abs] using hz
  · simpa only [sq_abs] using hw

/-- **Euler's four-term theorem, square exponent.** The product of four
positive terms in a nonconstant arithmetic progression is not a square.
There is no coprimality hypothesis. -/
theorem product_four_ne_square (n d q : ℕ) (hn : 0 < n) (hd : 0 < d) :
    n * (n + d) * (n + 2 * d) * (n + 3 * d) ≠ q ^ 2 := by
  intro h
  have hq : 0 < q := by
    have hpos : 0 < n * (n + d) * (n + 2 * d) * (n + 3 * d) := by positivity
    rw [h] at hpos
    by_contra hh
    have : q = 0 := by omega
    simp [this] at hpos
  have hI : (n : ℤ) * ((n : ℤ) + d) * ((n : ℤ) + 2 * d) *
      ((n : ℤ) + 3 * d) = (q : ℤ) ^ 2 := by exact_mod_cast h
  have hnI : (0 : ℤ) < n := by exact_mod_cast hn
  have hdI : (0 : ℤ) < d := by exact_mod_cast hd
  apply no_pair_pos (x := (d : ℤ) * (2 * n + 3 * d)) (y := (q : ℤ))
    (z := (n : ℤ) ^ 2 + 3 * n * d + 3 * (d : ℤ) ^ 2)
    (w := 2 * (n : ℤ) ^ 2 + 6 * n * d + 3 * (d : ℤ) ^ 2)
  · positivity
  · exact_mod_cast hq
  · linear_combination -hI
  · linear_combination -4 * hI

end EulerFour

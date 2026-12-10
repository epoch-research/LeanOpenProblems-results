import Mathlib

/-!
# Four-term arithmetic progressions and squares

An elementary infinite descent, based on the simultaneous Pythagorean-square
argument in Alf van der Poorten, *Fermat's Four Squares Theorem*, arXiv:0712.3850.
The descent is on a positive integer, not a finite collection of local tests.

## Main results

* `not_isSquare_four_ap`: Euler's theorem for all positive natural `n,d`,
  without a coprimality hypothesis.
* `not_isSquare_four_ap_rat`: the stronger positive-rational version.
* `no_four_rat_squares_in_ap`: Fermat's theorem for any nonzero rational
  common difference, including progressions with a zero endpoint.
* `four_rat_squares_in_ap_constant`: the equivalent two-quadrics statement.
* `euler_curve_points`: all affine rational points on `y²=x(x+1)(x+4)`.

## Proof

Primitive Pythagorean parametrizations give a strictly smaller positive
parameter for simultaneous squares `D²+4A²` and `D²+16A²`. Strong induction
closes this descent. Reduced rational numerators and denominators remove the
parity and coprimality restrictions. Explicit doubling identities then classify
the Euler curve, and a centered quartic transformation proves the product theorem.
No elliptic-curve rank computation, Mordell--Weil theorem, or unproved assumption
is used.

These are auxiliary classical results for Erdős 672; they do not by themselves
resolve the arbitrary-length, arbitrary-exponent conjecture.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

namespace APFourSquares

private lemma sq_mod_four (x : ℤ) : x ^ 2 % 4 = x % 2 := by
  have h₀ := Int.emod_nonneg x (by norm_num : (4 : ℤ) ≠ 0)
  have h₁ := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 4)
  interval_cases h : x % 4 <;>
    norm_num [sq, Int.mul_emod, h] <;> omega

private lemma coprime_two {x : ℤ} (hx : x % 2 = 1) : IsCoprime x 2 := by
  refine ⟨1, -(x / 2), ?_⟩
  omega

private lemma odd_sign {x : ℤ} (hx : x % 2 = 1) :
    ∃ e : ℤ, (e = x ∨ e = -x) ∧ e % 4 = 1 := by
  by_cases h : x % 4 = 1
  · exact ⟨x, Or.inl rfl, h⟩
  · refine ⟨-x, Or.inr rfl, ?_⟩
    omega

/-- A nonnegative factor of a square, coprime to its complementary factor,
    is a square. -/
private lemma square_of_coprime_mul {u v : ℤ} (hu : 0 ≤ u)
    (hc : IsCoprime u v) (hs : IsSquare (u * v)) : IsSquare u := by
  obtain ⟨w, hw⟩ := (isSquare_iff_exists_sq _).mp hs
  obtain ⟨z, hz | hz⟩ := Int.sq_of_isCoprime hc hw
  · exact (isSquare_iff_exists_sq _).mpr ⟨z, hz⟩
  · exact (isSquare_iff_exists_sq _).mpr ⟨0, by nlinarith [sq_nonneg z]⟩

/-- Two coprime nonnegative integers whose ratio is a rational square
    are themselves squares. -/
private lemma squares_of_ratio {u v b c : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : IsCoprime u v) (hb : b ≠ 0)
    (he : b ^ 2 * u = c ^ 2 * v) : IsSquare u ∧ IsSquare v := by
  have hs : IsSquare (u * v) := by
    apply Rat.isSquare_intCast_iff.mp
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨(v : ℚ) * c / b, ?_⟩
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have heq : (b : ℚ) ^ 2 * u = (c : ℚ) ^ 2 * v := by exact_mod_cast he
    push_cast
    field_simp
    linear_combination (v : ℚ) * heq
  exact ⟨square_of_coprime_mul hu hc hs,
    square_of_coprime_mul hv hc.symm (by simpa [mul_comm] using hs)⟩

/-- The only possible common prime divisors of these two forms would be
    2 or 3; oddness excludes 2 and a sum of two squares modulo 3 excludes 3. -/
private lemma forms_coprime {a d : ℤ} (h : IsCoprime a d) (hd : d % 2 = 1) :
    IsCoprime (4 * a ^ 2 + d ^ 2) (16 * a ^ 2 + d ^ 2) := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  by_contra hn
  obtain ⟨p, hp, hpL, hpR⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hL : (p : ℤ) ∣ 4 * a ^ 2 + d ^ 2 := Int.natCast_dvd.mpr hpL
  have hR : (p : ℤ) ∣ 16 * a ^ 2 + d ^ 2 := Int.natCast_dvd.mpr hpR
  have hLa : IsCoprime (4 * a ^ 2 + d ^ 2) (a ^ 2) := by
    simpa [add_comm] using (h.symm.pow (m := 2) (n := 2)).add_mul_right_left 4
  have hp12 : (p : ℤ) ∣ 12 := by
    apply (hLa.of_isCoprime_of_dvd_left hL).dvd_of_dvd_mul_right
    convert dvd_sub hR hL using 1; ring
  have hp12n : p ∣ 12 := by exact_mod_cast hp12
  have hp23 : p = 2 ∨ p = 3 := by
    have hple : p ≤ 12 := Nat.le_of_dvd (by norm_num) hp12n
    interval_cases p <;> norm_num at *
  rcases hp23 with rfl | rfl
  · have hLm := Int.emod_eq_zero_of_dvd hL
    norm_num [Int.add_emod, Int.mul_emod, sq, hd] at hLm
  · have hLm := Int.emod_eq_zero_of_dvd hL
    have ha₀ := Int.emod_nonneg a (by norm_num : (3 : ℤ) ≠ 0)
    have ha₁ := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 3)
    have hd₀ := Int.emod_nonneg d (by norm_num : (3 : ℤ) ≠ 0)
    have hd₁ := Int.emod_lt_of_pos d (by norm_num : (0 : ℤ) < 3)
    have hz : a % 3 = 0 ∧ d % 3 = 0 := by
      interval_cases ha : a % 3 <;> interval_cases hd' : d % 3
      all_goals norm_num [Int.add_emod, Int.mul_emod, sq, ha, hd'] at hLm
      all_goals simp_all
    have hu := h.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hz.1)
      (Int.dvd_of_emod_eq_zero hz.2)
    norm_num [Int.isUnit_iff] at hu

/-- A convenient signed, positive-parameter version of the primitive
    Pythagorean parametrization. -/
private lemma pythagorean_parameters {A D : ℤ} (hA : 0 < A) (hD : D % 4 = 1)
    (hc : IsCoprime A D) (hs : IsSquare (4 * A ^ 2 + D ^ 2)) :
    ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ m % 2 = 1 ∧ n % 2 = 0 ∧
      IsCoprime m n ∧ D = m ^ 2 - n ^ 2 ∧ A = m * n := by
  obtain ⟨z, hz⟩ := (isSquare_iff_exists_sq _).mp hs
  have hD2 : D % 2 = 1 := by omega
  have ht : PythagoreanTriple D (2 * A) |z| := by
    unfold PythagoreanTriple
    nlinarith [sq_abs z]
  have hcz : Int.gcd D (2 * A) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp ((coprime_two hD2).mul_right hc.symm)
  have hzpos : 0 < |z| := by
    have hz0 : z ≠ 0 := by intro hz0; subst z; nlinarith [sq_pos_of_pos hA, sq_nonneg D]
    exact abs_pos.mpr hz0
  obtain ⟨m, n, hDm, hAm, _, hmn, hpar, hm⟩ :=
    ht.coprime_classification' hcz hD2 hzpos
  have hAm' : A = m * n := by nlinarith [hAm]
  have hmp : 0 < m := by
    by_contra hm0
    have hmz : m = 0 := by omega
    simp [hmz] at hAm'
    omega
  have hnp : 0 < n := (mul_pos_iff_of_pos_left hmp).mp (hAm' ▸ hA)
  have hpar' : m % 2 = 1 ∧ n % 2 = 0 := by
    rcases hpar with hpar | hpar
    · have hmod := congrArg (fun t : ℤ => t % 4) hDm
      rw [Int.sub_emod, sq_mod_four, sq_mod_four, hpar.1, hpar.2, hD] at hmod
      norm_num at hmod
    · exact hpar
  exact ⟨m, n, hmp, hnp, hpar'.1, hpar'.2,
    Int.isCoprime_iff_gcd_eq_one.mpr hmn, hDm, hAm'⟩

/-- The infinite-descent step.  Its output has a strictly smaller positive
    first parameter, and satisfies the same simultaneous-square conditions. -/
private lemma descent_step {A D : ℤ} (hA : 0 < A) (hD : D % 4 = 1)
    (hc : IsCoprime A D) (hs : IsSquare (4 * A ^ 2 + D ^ 2))
    (ht : IsSquare (16 * A ^ 2 + D ^ 2)) :
    ∃ a d : ℤ, 0 < a ∧ a < A ∧ d % 2 = 1 ∧ IsCoprime a d ∧
      IsSquare (4 * a ^ 2 + d ^ 2) ∧ IsSquare (16 * a ^ 2 + d ^ 2) := by
  obtain ⟨m, n, hm, hn, hm2, hn2, hmn, hDm, hAm⟩ :=
    pythagorean_parameters hA hD hc hs
  have hD2 : D % 2 = 1 := by omega
  have hc' : IsCoprime (2 * A) D := (coprime_two hD2).symm.mul_left hc
  have ht' : IsSquare (4 * (2 * A) ^ 2 + D ^ 2) := by convert ht using 1; ring
  obtain ⟨p, q, hp, hq, hp2, hq2, hpq, hDp, hAp⟩ :=
    pythagorean_parameters (by omega : 0 < 2 * A) hD hc' ht'
  obtain ⟨N, hN⟩ := Int.dvd_of_emod_eq_zero hn2
  have hNpos : 0 < N := by omega
  have h4q : (4 : ℤ) ∣ q := by
    have h4p : IsCoprime (4 : ℤ) p := by
      simpa using ((coprime_two hp2).symm.pow_left (m := 2))
    apply h4p.dvd_of_dvd_mul_left
    refine ⟨m * N, ?_⟩
    nlinarith [hAm, hAp]
  obtain ⟨Q, hQ⟩ := h4q
  have hQpos : 0 < Q := by omega
  have hprod : m * N = p * Q := by nlinarith [hAm, hAp]
  have hmN : IsCoprime m N := hmn.of_isCoprime_of_dvd_right ⟨2, by omega⟩
  obtain ⟨d, c, b, hdpos, hcb, hmc, hpb⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left p (ne_of_gt hm))
  have hdpos' : (0 : ℤ) < d := by exact_mod_cast hdpos
  have hd0 : (d : ℤ) ≠ 0 := ne_of_gt hdpos'
  have hcpos : 0 < c := (mul_pos_iff_of_pos_right hdpos').mp (hmc ▸ hm)
  have hbpos : 0 < b := (mul_pos_iff_of_pos_right hdpos').mp (hpb ▸ hp)
  have hcb' : IsCoprime c b := Int.isCoprime_iff_gcd_eq_one.mpr hcb
  have hprod' : c * N = b * Q := by
    apply (mul_right_inj' hd0).mp
    rw [hmc, hpb] at hprod
    nlinarith [hprod]
  have hbN : b ∣ N := hcb'.symm.dvd_of_dvd_mul_left ⟨Q, hprod'⟩
  obtain ⟨a, hNa⟩ := hbN
  have hapos : 0 < a := (mul_pos_iff_of_pos_left hbpos).mp (hNa ▸ hNpos)
  have hQa : Q = c * a := by
    apply (mul_left_inj' (ne_of_gt hbpos)).mp
    rw [hNa] at hprod'
    nlinarith [hprod']
  have hca : IsCoprime a (d : ℤ) := by
    apply hmN.symm.mono
    · exact ⟨b, by nlinarith [hNa]⟩
    · exact ⟨c, by nlinarith [hmc]⟩
  have hd2 : (d : ℤ) % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (d : ℤ) with hd2 | hd2
    · rw [hmc, Int.mul_emod, hd2] at hm2
      norm_num at hm2
    · exact hd2
  have he : b ^ 2 * (4 * a ^ 2 + (d : ℤ) ^ 2) =
      c ^ 2 * (16 * a ^ 2 + (d : ℤ) ^ 2) := by
    rw [hmc, hN, hNa] at hDm
    rw [hpb, hQ, hQa] at hDp
    linear_combination hDm - hDp
  have hnew := squares_of_ratio (by positivity : 0 ≤ 4 * a ^ 2 + (d : ℤ) ^ 2)
    (by positivity : 0 ≤ 16 * a ^ 2 + (d : ℤ) ^ 2)
    (forms_coprime hca hd2) (ne_of_gt hbpos) he
  have haN : a ≤ N := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ b by omega) (le_of_lt hapos)
    nlinarith [hNa]
  have hNA : N < A := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) (le_of_lt hNpos)
    nlinarith [hAm]
  exact ⟨a, d, hapos, lt_of_le_of_lt haN hNA, hd2, hca, hnew⟩

/-- The completed infinite descent, with no bound on the parameters. -/
theorem no_simultaneous_odd {A D : ℤ} (hA : 0 < A) (hD : D % 2 = 1)
    (hc : IsCoprime A D) (hs : IsSquare (4 * A ^ 2 + D ^ 2))
    (ht : IsSquare (16 * A ^ 2 + D ^ 2)) : False := by
  have main : ∀ k : ℕ, ∀ A D : ℤ, A.natAbs = k → 0 < A → D % 2 = 1 →
      IsCoprime A D → IsSquare (4 * A ^ 2 + D ^ 2) →
      IsSquare (16 * A ^ 2 + D ^ 2) → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A D hAk hA hD hc hs ht
      obtain ⟨e, he, he4⟩ := odd_sign hD
      have hec : IsCoprime A e := by rcases he with rfl | rfl; exact hc; exact hc.neg_right
      have hes : IsSquare (4 * A ^ 2 + e ^ 2) := by
        rcases he with rfl | rfl <;> simpa only [neg_sq] using hs
      have het : IsSquare (16 * A ^ 2 + e ^ 2) := by
        rcases he with rfl | rfl <;> simpa only [neg_sq] using ht
      obtain ⟨a, d, ha, haA, hd, hcad, hsa, hta⟩ := descent_step hA he4 hec hes het
      have halt : a.natAbs < k := by
        rw [← hAk]
        exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (le_of_lt ha) haA
      exact ih a.natAbs halt a d rfl ha hd hcad hsa hta
  exact main A.natAbs A D rfl hA hD hc hs ht


private lemma even_of_odd_sum_square {x y : ℤ} (hy : y % 2 = 1)
    (hs : IsSquare (x ^ 2 + y ^ 2)) : x % 2 = 0 := by
  obtain ⟨z, hz⟩ := hs.exists_sq
  have hmod := congrArg (fun t : ℤ => t % 4) hz
  rw [Int.add_emod, sq_mod_four, sq_mod_four, sq_mod_four, hy] at hmod
  omega

private lemma square_of_four_mul {x : ℤ} (hs : IsSquare (4 * x)) : IsSquare x := by
  obtain ⟨z, hz⟩ := hs.exists_sq
  have hdiv : (2 : ℤ) ^ 2 ∣ z ^ 2 := ⟨x, by nlinarith [hz]⟩
  obtain ⟨w, hw⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdiv
  rw [hw] at hz
  exact (isSquare_iff_exists_sq _).mpr ⟨w, by nlinarith [hz]⟩

/-- Removing the parity restrictions from the simultaneous-square descent. -/
theorem no_simultaneous_primitive {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hc : IsCoprime x y) (hs : IsSquare (x ^ 2 + y ^ 2))
    (ht : IsSquare (x ^ 2 + 4 * y ^ 2)) : False := by
  rcases Int.emod_two_eq_zero_or_one y with hy2 | hy2
  · have hx2 : x % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one x with hx2 | hx2
      · have hu := hc.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hx2)
          (Int.dvd_of_emod_eq_zero hy2)
        norm_num [Int.isUnit_iff] at hu
      · exact hx2
    obtain ⟨A, hA⟩ := Int.dvd_of_emod_eq_zero hy2
    have hApos : 0 < A := by omega
    have hcA : IsCoprime A x := hc.symm.of_isCoprime_of_dvd_left ⟨2, by omega⟩
    apply no_simultaneous_odd hApos hx2 hcA
    · convert hs using 1; rw [hA]; ring
    · convert ht using 1; rw [hA]; ring
  · have hx2 := even_of_odd_sum_square hy2 hs
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hx2
    have hkpos : 0 < k := by omega
    have hsk : IsSquare (k ^ 2 + y ^ 2) := by
      apply square_of_four_mul
      convert ht using 1; rw [hk]; ring
    have hk2 := even_of_odd_sum_square hy2 hsk
    obtain ⟨A, hA⟩ := Int.dvd_of_emod_eq_zero hk2
    have hApos : 0 < A := by omega
    have hcA : IsCoprime A y := hc.of_isCoprime_of_dvd_left ⟨4, by omega⟩
    apply no_simultaneous_odd hApos hy2 hcA
    · convert hsk using 1; rw [hA]; ring
    · convert hs using 1; rw [hk, hA]; ring

/-- There is no nonzero rational `t` for which both `t²+1` and `t²+4`
    are squares.  Denominators are cleared using the reduced numerator and
    denominator; all primitive and parity conditions are discharged. -/
theorem no_simultaneous_rat {t : ℚ} (ht : t ≠ 0)
    (hs : IsSquare (t ^ 2 + 1)) (hu : IsSquare (t ^ 2 + 4)) : False := by
  have hd : (0 : ℤ) < t.den := by exact_mod_cast t.den_pos
  have hdq : (t.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt t.den_pos)
  have hn : (t.num : ℚ) = t * t.den := (div_eq_iff hdq).mp t.num_div_den
  have hsn : IsSquare (t.num ^ 2 + (t.den : ℤ) ^ 2) := by
    apply Rat.isSquare_intCast_iff.mp
    have he : ((t.num ^ 2 + (t.den : ℤ) ^ 2 : ℤ) : ℚ) =
        (t ^ 2 + 1) * (t.den : ℚ) ^ 2 := by
      push_cast
      rw [hn]
      ring
    rw [he]
    exact hs.mul (IsSquare.sq (t.den : ℚ))
  have hun : IsSquare (t.num ^ 2 + 4 * (t.den : ℤ) ^ 2) := by
    apply Rat.isSquare_intCast_iff.mp
    have he : ((t.num ^ 2 + 4 * (t.den : ℤ) ^ 2 : ℤ) : ℚ) =
        (t ^ 2 + 4) * (t.den : ℚ) ^ 2 := by
      push_cast
      rw [hn]
      ring
    rw [he]
    exact hu.mul (IsSquare.sq (t.den : ℚ))
  apply no_simultaneous_primitive (abs_pos.mpr (Rat.num_ne_zero.mpr ht)) hd
    (t.isCoprime_num_den.abs_left)
  · simpa only [sq_abs] using hsn
  · simpa only [sq_abs] using hun


/-- The elementary doubling identities on `y²=x(x+1)(x+4)` imply that
    every rational point with `y ≠ 0` has `x²=4`.  No elliptic-curve rank
    computation or Mordell--Weil theorem is used. -/
theorem euler_curve_x {x y : ℚ} (h : y ^ 2 = x * (x + 1) * (x + 4))
    (hy : y ≠ 0) : x ^ 2 = 4 := by
  by_contra hx
  have hnum : x ^ 2 - 4 ≠ 0 := sub_ne_zero.mpr hx
  have hden : 2 * y ≠ 0 := mul_ne_zero (by norm_num) hy
  apply no_simultaneous_rat (t := (x ^ 2 - 4) / (2 * y)) (div_ne_zero hnum hden)
  · apply (isSquare_iff_exists_sq _).mpr
    refine ⟨(x ^ 2 + 2 * x + 4) / (2 * y), ?_⟩
    field_simp
    nlinarith only [h]
  · apply (isSquare_iff_exists_sq _).mpr
    refine ⟨(x ^ 2 + 8 * x + 4) / (2 * y), ?_⟩
    field_simp
    nlinarith only [h]

/-- A complete affine rational-point classification of the Euler curve. -/
theorem euler_curve_points {x y : ℚ} (h : y ^ 2 = x * (x + 1) * (x + 4)) :
    (x = 0 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = -4 ∧ y = 0) ∨
    (x = 2 ∧ (y = 6 ∨ y = -6)) ∨ (x = -2 ∧ (y = 2 ∨ y = -2)) := by
  by_cases hy : y = 0
  · rw [hy, zero_pow (by decide : 2 ≠ 0)] at h
    have hx : x = 0 ∨ x = -1 ∨ x = -4 := by
      rcases mul_eq_zero.mp h.symm with h' | h'
      · rcases mul_eq_zero.mp h' with hx | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    rcases hx with rfl | rfl | rfl <;> simp [hy]
  · have hx2 := euler_curve_x h hy
    have hx : x = 2 ∨ x = -2 := by
      have he : (x - 2) * (x + 2) = 0 := by nlinarith [hx2]
      rcases mul_eq_zero.mp he with h' | h'
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hx with rfl | rfl
    · have hy' : y = 6 ∨ y = -6 := by
        have he : (y - 6) * (y + 6) = 0 := by nlinarith [h]
        rcases mul_eq_zero.mp he with h' | h'
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hy'⟩)))
    · have hy' : y = 2 ∨ y = -2 := by
        have he : (y - 2) * (y + 2) = 0 := by nlinarith [h]
        rcases mul_eq_zero.mp he with h' | h'
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hy'⟩)))

private lemma no_euler_curve_above_two {x y : ℚ} (hx : 2 < x)
    (h : y ^ 2 = x * (x + 1) * (x + 4)) : False := by
  have hxpos : 0 < x := by linarith
  have hpos : 0 < x * (x + 1) * (x + 4) := by positivity
  have hy : y ≠ 0 := by intro hy; rw [hy] at h; nlinarith
  have hx2 := euler_curve_x h hy
  nlinarith [sq_nonneg (x - 2)]

private lemma no_centered_product {x y : ℚ} (hx : 3 < x)
    (h : y ^ 2 = (x ^ 2 - 1) * (x ^ 2 - 9)) : False := by
  let u : ℚ := (x ^ 2 - 5 + |y|) / 2
  have hu : 2 < u := by
    dsimp [u]
    nlinarith [abs_nonneg y, sq_nonneg (x - 3)]
  have hquad : u ^ 2 + (5 - x ^ 2) * u + 4 = 0 := by
    dsimp [u]
    nlinarith only [h, sq_abs y]
  apply no_euler_curve_above_two (y := x * u) hu
  linear_combination -u * hquad

/-- **Euler's four-term theorem over the rationals.**  The product of four
    positive terms in a nonconstant increasing rational arithmetic progression
    is not a rational square.  There is no primitivity assumption. -/
theorem not_isSquare_four_ap_rat {n d : ℚ} (hn : 0 < n) (hd : 0 < d) :
    ¬ IsSquare (n * (n + d) * (n + 2 * d) * (n + 3 * d)) := by
  intro hs
  obtain ⟨z, hz⟩ := hs.exists_sq
  have hd0 : d ≠ 0 := ne_of_gt hd
  have hx : 3 < (2 * n + 3 * d) / d := by
    apply (lt_div_iff₀ hd).mpr
    linarith
  apply no_centered_product (y := 4 * z / d ^ 2) hx
  field_simp
  nlinarith only [hz]

/-- **Euler's four-term theorem.**  For all positive natural numbers `n,d`,
    `n(n+d)(n+2d)(n+3d)` is not a square.  In particular, `n` and `d` need not
    be coprime. -/
theorem not_isSquare_four_ap {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    ¬ IsSquare (n * (n + d) * (n + 2 * d) * (n + 3 * d)) := by
  intro hs
  apply not_isSquare_four_ap_rat (n := (n : ℚ)) (d := (d : ℚ))
    (by exact_mod_cast hn) (by exact_mod_cast hd)
  have hq := Rat.isSquare_natCast_iff.mpr hs
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hq

/-- The equality form of Euler's theorem, convenient for Diophantine uses. -/
theorem four_ap_product_ne_square {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (m : ℕ) :
    n * (n + d) * (n + 2 * d) * (n + 3 * d) ≠ m ^ 2 := by
  intro h
  exact not_isSquare_four_ap hn hd ((isSquare_iff_exists_sq _).mpr ⟨m, h⟩)


private lemma no_four_rat_squares_increasing {n d : ℚ} (hd : 0 < d)
    (h₀ : IsSquare n) (h₁ : IsSquare (n + d))
    (h₂ : IsSquare (n + 2 * d)) (h₃ : IsSquare (n + 3 * d)) : False := by
  rcases eq_or_lt_of_le h₀.nonneg with hn | hn
  · have hn' : n = 0 := hn.symm
    subst n
    simp only [zero_add] at h₁ h₂
    have htwo : IsSquare (2 : ℚ) := by
      have hh := h₂.div h₁
      simpa only [mul_div_cancel_right₀ _ (ne_of_gt hd)] using hh
    norm_num at htwo
  · exact not_isSquare_four_ap_rat hn hd (((h₀.mul h₁).mul h₂).mul h₃)

/-- **Fermat's four-square theorem.**  There are no four distinct rational
    squares in arithmetic progression.  The initial term may be zero and
    the nonzero common difference may have either sign. -/
theorem no_four_rat_squares_in_ap {n d : ℚ} (hd : d ≠ 0) :
    ¬ (IsSquare n ∧ IsSquare (n + d) ∧
      IsSquare (n + 2 * d) ∧ IsSquare (n + 3 * d)) := by
  rintro ⟨h₀, h₁, h₂, h₃⟩
  rcases lt_or_gt_of_ne hd with hdneg | hdpos
  · apply no_four_rat_squares_increasing (n := n + 3 * d) (d := -d)
      (neg_pos.mpr hdneg) h₃
    · convert h₂ using 1; ring
    · convert h₁ using 1; ring
    · convert h₀ using 1; ring
  · exact no_four_rat_squares_increasing hdpos h₀ h₁ h₂ h₃

/-- Equivalently, every rational solution of the two four-square AP
    quadrics is a constant progression of squares. -/
theorem four_rat_squares_in_ap_constant {a b c e : ℚ}
    (h₁ : a ^ 2 + c ^ 2 = 2 * b ^ 2) (h₂ : b ^ 2 + e ^ 2 = 2 * c ^ 2) :
    a ^ 2 = b ^ 2 ∧ b ^ 2 = c ^ 2 ∧ c ^ 2 = e ^ 2 := by
  have hstep : b ^ 2 - a ^ 2 = 0 := by
    by_contra hd
    apply no_four_rat_squares_in_ap (n := a ^ 2) hd
    refine ⟨IsSquare.sq a, ?_, ?_, ?_⟩
    · rw [show a ^ 2 + (b ^ 2 - a ^ 2) = b ^ 2 by ring]
      exact IsSquare.sq b
    · rw [show a ^ 2 + 2 * (b ^ 2 - a ^ 2) = c ^ 2 by linarith]
      exact IsSquare.sq c
    · rw [show a ^ 2 + 3 * (b ^ 2 - a ^ 2) = e ^ 2 by linarith]
      exact IsSquare.sq e
  exact ⟨by linarith, by linarith, by linarith⟩

end APFourSquares


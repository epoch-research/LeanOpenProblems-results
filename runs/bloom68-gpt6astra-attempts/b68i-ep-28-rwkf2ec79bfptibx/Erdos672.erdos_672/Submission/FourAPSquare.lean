import Mathlib

/-!
# A square cannot be the product of four positive terms in arithmetic progression

This file proves the four-term, square-exponent case only, not Erdős problem 672.
The proof uses elementary infinite descent on simultaneous Pythagorean triples.
Its mathematical starting point is the descent described by A. van der Poorten,
*Fermat's Four Squares Theorem*, arXiv:0712.3850.  The sign and coprimality steps
of that descent are made explicit here.  No elliptic-curve rank computation is used.
-/

set_option autoImplicit false

namespace FourAPSquare

private lemma even_sq_mod_four {a : ℤ} (h : a % 2 = 0) : a ^ 2 % 4 = 0 := by
  have ha : a % 4 = 0 ∨ a % 4 = 2 := by omega
  rcases ha with ha | ha <;> norm_num [pow_two, Int.mul_emod, ha]

private lemma odd_sq_mod_four {a : ℤ} (h : a % 2 = 1) : a ^ 2 % 4 = 1 := by
  have ha : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases ha with ha | ha <;> norm_num [pow_two, Int.mul_emod, ha]

private lemma odd_of_mul_odd {a b : ℤ} (h : (a * b) % 2 = 1) : b % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · simp [Int.mul_emod, hb] at h
  · exact hb

private lemma three_dvd_of_dvd_sq_add_sq {a b : ℤ} (h : 3 ∣ a ^ 2 + b ^ 2) :
    3 ∣ a ∧ 3 ∣ b := by
  have hm := Int.emod_eq_zero_of_dvd h
  have ha0 : 0 ≤ a % 3 := Int.emod_nonneg _ (by norm_num)
  have ha3 : a % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have hb0 : 0 ≤ b % 3 := Int.emod_nonneg _ (by norm_num)
  have hb3 : b % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    norm_num [Int.add_emod, pow_two, Int.mul_emod, ha, hb] at hm
  exact ⟨Int.dvd_of_emod_eq_zero ha, Int.dvd_of_emod_eq_zero hb⟩

/-- The two quadratic forms occurring after the descent factorization are coprime. -/
private lemma coprime_quadratic_forms {a b : ℤ} (h : IsCoprime a b) :
    IsCoprime (a ^ 2 + b ^ 2) (4 * a ^ 2 + b ^ 2) := by
  have h3 : IsCoprime (a ^ 2 + b ^ 2) (3 : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, show Int.natAbs (3 : ℤ) = 3 from rfl,
      Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
    intro hd
    have hd' : (3 : ℤ) ∣ a ^ 2 + b ^ 2 := Int.natCast_dvd.mpr hd
    obtain ⟨ha, hb⟩ := three_dvd_of_dvd_sq_add_sq hd'
    have := h.isUnit_of_dvd' ha hb
    norm_num [Int.isUnit_iff] at this
  have ha : IsCoprime (a ^ 2 + b ^ 2) (a ^ 2) := by
    simpa only [one_mul] using (h.pow (m := 2) (n := 2)).symm.mul_add_right_left 1
  have hh := (h3.mul_right ha).mul_add_right_right 1
  rwa [show 1 * (a ^ 2 + b ^ 2) + 3 * a ^ 2 = 4 * a ^ 2 + b ^ 2 by ring] at hh

/-- A ratio of coprime positive integers which is a rational square has square
numerator (in the homogeneous form used below). -/
private lemma square_of_coprime_ratio {A B b c : ℤ} (hAB : IsCoprime A B)
    (hA : 0 < A) (hb : b ≠ 0) (heq : b ^ 2 * A = c ^ 2 * B) :
    ∃ r : ℤ, A = r ^ 2 := by
  have hdiv : b ∣ c * B := by
    apply (Int.pow_dvd_pow_iff two_ne_zero).mp
    refine ⟨A * B, ?_⟩
    linear_combination -B * heq
  obtain ⟨r, hr⟩ := hdiv
  have hprod : A * B = r ^ 2 := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 hb))
    linear_combination B * heq + (c * B + b * r) * hr
  obtain ⟨s, hs | hs⟩ := Int.sq_of_isCoprime hAB hprod
  · exact ⟨s, hs⟩
  · have := sq_nonneg s
    omega

/-- Orient a primitive Pythagorean parametrization so that its first parameter
is even. Squaring the odd leg avoids a premature choice of sign. -/
private lemma oriented_parameters {x y z : ℤ} (hy : 0 < y) (hx : x % 2 = 1)
    (hcop : IsCoprime x y) (heq : x ^ 2 + y ^ 2 = z ^ 2) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ IsCoprime u v ∧ u % 2 = 0 ∧ v % 2 = 1 ∧
      y = 2 * u * v ∧ x ^ 2 = (u ^ 2 - v ^ 2) ^ 2 := by
  have hz : 0 < |z| := by
    apply abs_pos.mpr
    intro hz
    subst z
    nlinarith [sq_nonneg x, sq_pos_of_pos hy]
  have ht : PythagoreanTriple x y |z| := by
    simpa only [PythagoreanTriple, ← sq, sq_abs] using heq
  obtain ⟨m, n, hxmn, hymn, _, hmn, hpar, hm⟩ :=
    ht.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hcop) hx hz
  have hmpos : 0 < m := by
    by_contra hh
    have hm0 : m = 0 := by omega
    simp [hm0] at hymn
    omega
  have hnpos : 0 < n := by
    have : 0 < 2 * m * n := by omega
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < 2 * m)).mp this
  have hcp : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hmn
  rcases hpar with ⟨hm2, hn2⟩ | ⟨hm2, hn2⟩
  · refine ⟨m, n, hmpos, hnpos, hcp, hm2, hn2, hymn, ?_⟩
    rw [hxmn]
  · refine ⟨n, m, hnpos, hmpos, hcp.symm, hn2, hm2, ?_, ?_⟩
    · nlinarith [hymn]
    · rw [hxmn]
      ring

/-- Factor two equal products through the gcd of their first factors. -/
private lemma product_factorization {u v w t : ℤ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (_ht : 0 < t)
    (hcp : IsCoprime u v) (heq : u * v = w * t) :
    ∃ g b c d : ℤ, 0 < g ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ IsCoprime g d ∧
      u = g * b ∧ w = g * c ∧ v = c * d ∧ t = b * d := by
  obtain ⟨g, b, c, hg, hbc, hub, hwc⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left w (ne_of_gt hu))
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have hb : 0 < b := (mul_pos_iff_of_pos_right hg').mp (hub ▸ hu)
  have hc : 0 < c := (mul_pos_iff_of_pos_right hg').mp (hwc ▸ hw)
  have hbv : b * v = c * t := by
    apply mul_right_cancel₀ (ne_of_gt hg')
    rw [hub, hwc] at heq
    linear_combination heq
  have hcdiv : c ∣ v :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hbc).symm.dvd_of_dvd_mul_left ⟨t, hbv⟩
  obtain ⟨d, hvd⟩ := hcdiv
  have hd : 0 < d := (mul_pos_iff_of_pos_left hc).mp (hvd ▸ hv)
  have htd : t = b * d := by
    apply mul_left_cancel₀ (ne_of_gt hc)
    linear_combination -hbv + b * hvd
  have hgd : IsCoprime (g : ℤ) d := by
    apply (hcp.of_isCoprime_of_dvd_left (show (g : ℤ) ∣ u from ?_)).of_isCoprime_of_dvd_right
    · exact ⟨c, by rw [hvd]; ring⟩
    · exact ⟨b, by rw [hub]; ring⟩
  exact ⟨g, b, c, d, hg', hb, hc, hd, hgd,
    by rw [hub]; ring, by rw [hwc]; ring, hvd, htd⟩

/-- The elementary descent: a primitive solution with odd first coordinate
produces another such solution with a strictly smaller positive second coordinate. -/
private lemma concordant_descent {x y z w : ℤ}
    (hx : x % 2 = 1) (hy : 0 < y) (hcp : IsCoprime x y)
    (h₁ : x ^ 2 + y ^ 2 = z ^ 2) (h₂ : x ^ 2 + 4 * y ^ 2 = w ^ 2) :
    ∃ x' y' z' w' : ℤ, x' % 2 = 1 ∧ 0 < y' ∧ y' < y ∧ IsCoprime x' y' ∧
      x' ^ 2 + y' ^ 2 = z' ^ 2 ∧ x' ^ 2 + 4 * y' ^ 2 = w' ^ 2 := by
  obtain ⟨u, v, hu, hv, huv, hu2, hv2, hyuv, hxuv⟩ :=
    oriented_parameters hy hx hcp h₁
  have hcp₂ : IsCoprime x (2 * y) :=
    (Int.isCoprime_two_right.mpr (Int.odd_iff.mpr hx)).mul_right hcp
  have h₂' : x ^ 2 + (2 * y) ^ 2 = w ^ 2 := by nlinarith only [h₂]
  obtain ⟨r, s, hr, hs, _, hr2, hs2, hyrs, hxrs⟩ :=
    oriented_parameters (by omega : 0 < 2 * y) hx hcp₂ h₂'
  obtain ⟨t, hrt⟩ := Int.dvd_of_emod_eq_zero hr2
  have ht : 0 < t := by omega
  have hprod : u * v = t * s := by rw [hrt] at hyrs; nlinarith only [hyuv, hyrs]
  obtain ⟨g, b, c, d, hg, hb, hc, hd, hgd, hub, htc, hvd, hsd⟩ :=
    product_factorization hu hv ht hs huv hprod
  have hdiff : u ^ 2 - v ^ 2 = r ^ 2 - s ^ 2 := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hxuv.symm.trans hxrs) with hh | hh
    · exact hh
    · have hmod₁ : (u ^ 2 - v ^ 2) % 4 = 3 := by
        rw [Int.sub_emod, even_sq_mod_four hu2, odd_sq_mod_four hv2]
        norm_num
      have hmod₂ : (r ^ 2 - s ^ 2) % 4 = 3 := by
        rw [Int.sub_emod, even_sq_mod_four hr2, odd_sq_mod_four hs2]
        norm_num
      have hzero : (u ^ 2 - v ^ 2) + (r ^ 2 - s ^ 2) = 0 := by omega
      have hhmod := congrArg (fun a : ℤ => a % 4) hzero
      norm_num [Int.add_emod, hmod₁, hmod₂] at hhmod
  have hratio : b ^ 2 * (g ^ 2 + d ^ 2) = c ^ 2 * (4 * g ^ 2 + d ^ 2) := by
    rw [hub, hvd, hrt, htc, hsd] at hdiff
    linear_combination hdiff
  have hforms := coprime_quadratic_forms hgd
  obtain ⟨z', hz'⟩ := square_of_coprime_ratio hforms
    (by positivity : 0 < g ^ 2 + d ^ 2) (ne_of_gt hb) hratio
  obtain ⟨w', hw'⟩ := square_of_coprime_ratio hforms.symm
    (by positivity : 0 < 4 * g ^ 2 + d ^ 2) (ne_of_gt hc) hratio.symm
  have hd2 : d % 2 = 1 := odd_of_mul_odd (hvd ▸ hv2)
  have hgu : g ≤ u := by
    rw [hub]
    exact le_mul_of_one_le_right hg.le (by omega)
  have huy : u < y := by
    have : u ≤ u * v := le_mul_of_one_le_right hu.le (by omega)
    nlinarith only [hyuv, this, hu]
  refine ⟨d, g, z', w', hd2, hg, hgu.trans_lt huy, hgd.symm, ?_, ?_⟩
  · simpa only [add_comm] using hz'
  · simpa only [add_comm] using hw'

private lemma no_concordant_odd_aux (m : ℕ) :
    ∀ x y z w : ℤ, y.natAbs = m → x % 2 = 1 → 0 < y → IsCoprime x y →
      x ^ 2 + y ^ 2 = z ^ 2 → x ^ 2 + 4 * y ^ 2 = w ^ 2 → False := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x y z w hm hx hy hcp h₁ h₂
    obtain ⟨x', y', z', w', hx', hy', hlt, hcp', h₁', h₂'⟩ :=
      concordant_descent hx hy hcp h₁ h₂
    have hsize : y'.natAbs < m := by
      rw [← hm]
      apply Int.ofNat_lt.mp
      rw [← Int.eq_natAbs_of_nonneg hy'.le, ← Int.eq_natAbs_of_nonneg hy.le]
      exact hlt
    exact ih y'.natAbs hsize x' y' z' w' rfl hx' hy' hcp' h₁' h₂'

private lemma no_concordant_odd {x y z w : ℤ}
    (hx : x % 2 = 1) (hy : 0 < y) (hcp : IsCoprime x y)
    (h₁ : x ^ 2 + y ^ 2 = z ^ 2) (h₂ : x ^ 2 + 4 * y ^ 2 = w ^ 2) : False :=
  no_concordant_odd_aux y.natAbs x y z w rfl hx hy hcp h₁ h₂

/-- Remove a common factor from both simultaneous Pythagorean equations. -/
private lemma normalize_concordant {x y z w : ℤ} (hx : 0 < x) (hy : 0 < y)
    (h₁ : x ^ 2 + y ^ 2 = z ^ 2) (h₂ : x ^ 2 + 4 * y ^ 2 = w ^ 2) :
    ∃ a b c e : ℤ, 0 < a ∧ 0 < b ∧ IsCoprime a b ∧
      a ^ 2 + b ^ 2 = c ^ 2 ∧ a ^ 2 + 4 * b ^ 2 = e ^ 2 := by
  obtain ⟨g, a, b, hg, hab, hxa, hyb⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left y (ne_of_gt hx))
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have ha : 0 < a := (mul_pos_iff_of_pos_right hg').mp (hxa ▸ hx)
  have hb : 0 < b := (mul_pos_iff_of_pos_right hg').mp (hyb ▸ hy)
  have hgz : (g : ℤ) ∣ z := by
    apply (Int.pow_dvd_pow_iff two_ne_zero).mp
    refine ⟨a ^ 2 + b ^ 2, ?_⟩
    rw [← h₁, hxa, hyb]
    ring
  have hgw : (g : ℤ) ∣ w := by
    apply (Int.pow_dvd_pow_iff two_ne_zero).mp
    refine ⟨a ^ 2 + 4 * b ^ 2, ?_⟩
    rw [← h₂, hxa, hyb]
    ring
  obtain ⟨c, hzc⟩ := hgz
  obtain ⟨e, hwe⟩ := hgw
  refine ⟨a, b, c, e, ha, hb, Int.isCoprime_iff_gcd_eq_one.mpr hab, ?_, ?_⟩
  · apply mul_right_cancel₀ (pow_ne_zero 2 (ne_of_gt hg'))
    rw [hxa, hyb, hzc] at h₁
    linear_combination h₁
  · apply mul_right_cancel₀ (pow_ne_zero 2 (ne_of_gt hg'))
    rw [hxa, hyb, hwe] at h₂
    linear_combination h₂

/-- Euler's simultaneous-squares obstruction, with no coprimality assumption:
`x² + y²` and `x² + 4y²` cannot both be squares for positive integers `x,y`. -/
theorem no_concordant_squares {x y z w : ℤ} (hx : 0 < x) (hy : 0 < y)
    (h₁ : x ^ 2 + y ^ 2 = z ^ 2) (h₂ : x ^ 2 + 4 * y ^ 2 = w ^ 2) : False := by
  obtain ⟨a, b, c, e, ha, hb, hab, h₁, h₂⟩ := normalize_concordant hx hy h₁ h₂
  have ht : PythagoreanTriple a b c := by
    simpa only [PythagoreanTriple, ← sq] using h₁
  rcases ht.even_odd_of_coprime (Int.isCoprime_iff_gcd_eq_one.mp hab) with
    ⟨ha2, hb2⟩ | ⟨ha2, _⟩
  · obtain ⟨a', haa⟩ := Int.dvd_of_emod_eq_zero ha2
    have ha' : 0 < a' := by omega
    have he2 : (2 : ℤ) ∣ e := by
      apply (Int.pow_dvd_pow_iff two_ne_zero).mp
      refine ⟨a' ^ 2 + b ^ 2, ?_⟩
      rw [← h₂, haa]
      ring
    obtain ⟨e', hee⟩ := he2
    have hba' : IsCoprime b a' := hab.symm.of_isCoprime_of_dvd_right
      ⟨2, by rw [haa]; ring⟩
    apply no_concordant_odd hb2 ha' hba' (z := e') (w := c)
    · rw [haa, hee] at h₂
      nlinarith only [h₂]
    · rw [haa] at h₁
      nlinarith only [h₁]
  · exact no_concordant_odd ha2 hb hab h₁ h₂

/-- **Euler's four-term theorem.** The product of four distinct positive
integer terms in arithmetic progression is not a square. No coprimality
assumption on the initial term and the common difference is needed. -/
theorem four_ap_product_ne_square (n d q : ℕ) (hn : 0 < n) (hd : 0 < d) :
    n * (n + d) * (n + 2 * d) * (n + 3 * d) ≠ q ^ 2 := by
  intro heq
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hq : 0 < q := by
    by_contra hh
    have hq0 : q = 0 := by omega
    have hprod : 0 < n * (n + d) * (n + 2 * d) * (n + 3 * d) := by positivity
    rw [heq, hq0] at hprod
    norm_num at hprod
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have heq' : (n : ℤ) * (n + d) * (n + 2 * d) * (n + 3 * d) = (q : ℤ) ^ 2 := by
    exact_mod_cast heq
  apply no_concordant_squares
    (x := (d : ℤ) * (2 * (n : ℤ) + 3 * (d : ℤ))) (y := (q : ℤ))
    (z := (n : ℤ) ^ 2 + 3 * (n : ℤ) * (d : ℤ) + 3 * (d : ℤ) ^ 2)
    (w := 2 * (n : ℤ) ^ 2 + 6 * (n : ℤ) * (d : ℤ) + 3 * (d : ℤ) ^ 2)
    (by positivity) hq'
  · linear_combination -heq'
  · linear_combination -4 * heq'

end FourAPSquare


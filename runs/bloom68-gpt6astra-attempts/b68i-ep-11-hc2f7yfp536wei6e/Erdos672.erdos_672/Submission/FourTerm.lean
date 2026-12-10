import Mathlib

/-!
# Euler's four-term product obstruction

The elementary descent in this file is on
simultaneous Pythagorean forms, not on the assertion that the four factors
are individually squares.

The elementary simultaneous-forms descent is in the spirit of Euler; see
Alf van der Poorten, *Fermat’s Four Squares Theorem*, arXiv:0712.3850.
Here its gcd, sign, positivity, and strict-decrease details are proved explicitly.
The final polynomial bridge handles the product-square hypothesis directly.
-/

namespace Erdos672.FourTerm

private lemma sq_mod_four (a : ℤ) : a ^ 2 % 4 = a % 2 := by
  have h0 := Int.emod_nonneg a (by norm_num : (4 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 4)
  interval_cases h : a % 4 <;> norm_num [sq, Int.mul_emod, h] <;> omega

private lemma three_dvd_of_dvd_sq_add_sq {a b : ℤ} (h : 3 ∣ a ^ 2 + b ^ 2) :
    3 ∣ a ∧ 3 ∣ b := by
  rw [Int.dvd_iff_emod_eq_zero] at h
  simp only [sq, Int.add_emod, Int.mul_emod, Int.emod_emod] at h
  have ha0 := Int.emod_nonneg a (by norm_num : (3 : ℤ) ≠ 0)
  have ha3 := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 3)
  have hb0 := Int.emod_nonneg b (by norm_num : (3 : ℤ) ≠ 0)
  have hb3 := Int.emod_lt_of_pos b (by norm_num : (0 : ℤ) < 3)
  interval_cases ha : a % 3 <;> interval_cases hb : b % 3 <;>
    norm_num [ha, hb] at h
  all_goals
    exact ⟨Int.dvd_of_emod_eq_zero ha, Int.dvd_of_emod_eq_zero hb⟩

private lemma coprime_concordant {a b : ℤ} (hab : IsCoprime a b) :
    IsCoprime (a ^ 2 + b ^ 2) (a ^ 2 + 4 * b ^ 2) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  by_contra hg
  obtain ⟨p, hp, hpA, hpB⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
  have hA : (p : ℤ) ∣ a ^ 2 + b ^ 2 := Int.natCast_dvd.mpr hpA
  have hB : (p : ℤ) ∣ a ^ 2 + 4 * b ^ 2 := Int.natCast_dvd.mpr hpB
  have h3b : (p : ℤ) ∣ 3 * b ^ 2 := by
    have hh : a ^ 2 + 4 * b ^ 2 - (a ^ 2 + b ^ 2) = 3 * b ^ 2 := by ring
    rw [← hh]
    exact dvd_sub hB hA
  have hpb : (p : ℤ) ∣ b := by
    rcases Int.Prime.dvd_mul' hp h3b with h3 | hb
    · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
        (by exact_mod_cast h3)
      subst p
      exact (three_dvd_of_dvd_sq_add_sq hA).2
    · exact Int.Prime.dvd_pow' hp hb
  have hpa : (p : ℤ) ∣ a := by
    apply Int.Prime.dvd_pow' hp (k := 2)
    exact (dvd_add_left (dvd_pow hpb (by omega : 2 ≠ 0))).mp hA
  have hunit := hab.isUnit_of_dvd' hpa hpb
  exact hp.not_dvd_one (by exact_mod_cast (isUnit_iff_dvd_one.mp hunit))

/-- Equality of two reduced ratios of squares. -/
private lemma reduced_sq_ratio {A B b c : ℤ} (hA : 0 < A)
    (hAB : IsCoprime A B) (hbc : IsCoprime b c) (hb : b ≠ 0)
    (heq : c ^ 2 * A = b ^ 2 * B) : A = b ^ 2 ∧ B = c ^ 2 := by
  have hbA : b ^ 2 ∣ A := hbc.pow.dvd_of_dvd_mul_left
    (show b ^ 2 ∣ c ^ 2 * A by rw [heq]; exact dvd_mul_right _ _)
  obtain ⟨e, he⟩ := hbA
  have hB : B = c ^ 2 * e := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    linear_combination -heq + c ^ 2 * he
  have hu : IsUnit e := hAB.isUnit_of_dvd'
    (by rw [he]; exact dvd_mul_left _ _)
    (by rw [hB]; exact dvd_mul_left _ _)
  have he1 : e = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h
    · exact h
    · rw [h] at he
      nlinarith [sq_nonneg b]
  simpa [he1] using And.intro he hB

/-- Primitive parametrization with the even parameter first, using the sign
of the odd leg modulo four.  The odd leg is allowed to be negative. -/
private lemma even_parameter {x y z : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hx : x % 4 = 3)
    (h : x ^ 2 + y ^ 2 = z ^ 2) :
    ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ IsCoprime m n ∧
      m % 2 = 0 ∧ n % 2 = 1 ∧ x = m ^ 2 - n ^ 2 ∧ y = 2 * m * n := by
  have hz : 0 < |z| := by
    apply abs_pos.mpr
    intro hz
    rw [hz] at h
    nlinarith [sq_nonneg x, sq_pos_of_pos hy]
  have ht : PythagoreanTriple x y |z| := by
    simpa [PythagoreanTriple, sq_abs, ← sq] using h
  obtain ⟨m, n, hm, hn, _, hmn, hpar, hm0⟩ := ht.coprime_classification'
    (Int.isCoprime_iff_gcd_eq_one.mp hxy) (by omega) hz
  have hmpos : 0 < m := by
    by_contra hh
    have : m = 0 := by omega
    simp [this] at hn
    omega
  have hnpos : 0 < n := by
    have : 0 < 2 * m * n := by omega
    exact (mul_pos_iff_of_pos_left (by omega : (0 : ℤ) < 2 * m)).mp this
  have hm2 : m % 2 = 0 := by
    have hx' := congrArg (fun t : ℤ => t % 4) hm
    rw [Int.sub_emod, sq_mod_four, sq_mod_four] at hx'
    rcases hpar with hpar | hpar
    · exact hpar.1
    · norm_num [hpar.1, hpar.2, hx] at hx'
  refine ⟨m, n, hmpos, hnpos, Int.isCoprime_iff_gcd_eq_one.mpr hmn, hm2, ?_, hm, hn⟩
  rcases hpar with hpar | hpar <;> omega

/-- The actual descent: the new positive second leg is smaller than the old one. -/
private lemma descent_step {x y z t : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hx : x % 4 = 3)
    (h1 : x ^ 2 + y ^ 2 = z ^ 2) (h2 : x ^ 2 + 4 * y ^ 2 = t ^ 2) :
    ∃ x' y' z' t' : ℤ, 0 < y' ∧ y' < y ∧ x' % 2 = 1 ∧
      IsCoprime x' y' ∧ x' ^ 2 + y' ^ 2 = z' ^ 2 ∧
      x' ^ 2 + 4 * y' ^ 2 = t' ^ 2 := by
  obtain ⟨m, n, hm, hn, hmn, _, hn2, hxm, hym⟩ := even_parameter hy hxy hx h1
  have hx2 : IsCoprime x 2 := Int.isCoprime_two_right.mpr (Int.odd_iff.mpr (by omega))
  obtain ⟨p, r, hp, hr, hpr, _, hr2, hxp, hyp⟩ :=
    even_parameter (by omega : 0 < 2 * y) (hx2.mul_right hxy) hx
      (show x ^ 2 + (2 * y) ^ 2 = t ^ 2 by nlinarith [h2])
  have hnr : 0 < Int.gcd n r := Nat.pos_of_ne_zero (fun h =>
    (ne_of_gt hn) (Int.gcd_eq_zero_iff.mp h).1)
  obtain ⟨g, b, c, hg, hbc, hnb, hrc⟩ := Int.exists_gcd_one' hnr
  have hd : (0 : ℤ) < g := by exact_mod_cast hg
  have hb : 0 < b := (mul_pos_iff_of_pos_right hd).mp (by rw [← hnb]; exact hn)
  have hc : 0 < c := (mul_pos_iff_of_pos_right hd).mp (by rw [← hrc]; exact hr)
  have hno : Odd b ∧ Odd (g : ℤ) := by
    rw [← Int.odd_mul, ← hnb]
    exact Int.odd_iff.mpr hn2
  have hro : Odd c ∧ Odd (g : ℤ) := by
    rw [← Int.odd_mul, ← hrc]
    exact Int.odd_iff.mpr hr2
  have hbc' : IsCoprime b c := Int.isCoprime_iff_gcd_eq_one.mpr hbc
  have hprod : p * r = 2 * m * n := by nlinarith only [hym, hyp]
  have hpc : p * c = 2 * m * b := by
    apply mul_right_cancel₀ (ne_of_gt hd)
    calc
      p * c * (g : ℤ) = p * r := by rw [hrc]; ring
      _ = 2 * m * n := hprod
      _ = 2 * m * b * (g : ℤ) := by rw [hnb]; ring
  have hc2 : IsCoprime c 2 := Int.isCoprime_two_right.mpr hro.1
  have hcm : c ∣ m := (hc2.mul_right hbc'.symm).dvd_of_dvd_mul_right
    (show c ∣ m * (2 * b) from ⟨p, by nlinarith only [hpc]⟩)
  obtain ⟨a, hma⟩ := hcm
  have ha : 0 < a := (mul_pos_iff_of_pos_left hc).mp (by rw [← hma]; exact hm)
  have hpab : p = 2 * a * b := by
    apply mul_right_cancel₀ (ne_of_gt hc)
    rw [hma] at hpc
    linear_combination hpc
  have han : IsCoprime a n :=
    hmn.of_isCoprime_of_dvd_left (show a ∣ m by rw [hma]; exact dvd_mul_left _ _)
  have had : IsCoprime a (g : ℤ) :=
    han.of_isCoprime_of_dvd_right (show (g : ℤ) ∣ n by rw [hnb]; exact dvd_mul_left _ _)
  have heq : c ^ 2 * ((g : ℤ) ^ 2 + a ^ 2) =
      b ^ 2 * ((g : ℤ) ^ 2 + 4 * a ^ 2) := by
    rw [hma, hnb] at hxm
    rw [hpab, hrc] at hxp
    linear_combination hxp - hxm
  obtain ⟨hA, hB⟩ := reduced_sq_ratio (by positivity : 0 < (g : ℤ) ^ 2 + a ^ 2)
    (coprime_concordant had.symm) hbc' (ne_of_gt hb) heq
  have hay : a < y := by
    have ham : a ≤ m := by rw [hma]; nlinarith only [ha, hc]
    have hmn' : m ≤ m * n := by
      nlinarith only [mul_nonneg (le_of_lt hm) (by omega : 0 ≤ n - 1)]
    nlinarith only [hym, ham, hmn', hm]
  exact ⟨g, a, b, c, ha, hay, Int.odd_iff.mp hno.2, had.symm, hA, hB⟩

private theorem no_primitive_odd {x y z t : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hx : x % 2 = 1)
    (h1 : x ^ 2 + y ^ 2 = z ^ 2) (h2 : x ^ 2 + 4 * y ^ 2 = t ^ 2) : False := by
  suffices aux : ∀ N : ℕ, ∀ x y z t : ℤ, 0 < y → IsCoprime x y → x % 2 = 1 →
      x ^ 2 + y ^ 2 = z ^ 2 → x ^ 2 + 4 * y ^ 2 = t ^ 2 → y.natAbs = N → False by
    exact aux y.natAbs x y z t hy hxy hx h1 h2 rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro x y z t hy hxy hx h1 h2 hN
    have hs : ∃ x' y' z' t' : ℤ, 0 < y' ∧ y' < y ∧ x' % 2 = 1 ∧
        IsCoprime x' y' ∧ x' ^ 2 + y' ^ 2 = z' ^ 2 ∧
        x' ^ 2 + 4 * y' ^ 2 = t' ^ 2 := by
      by_cases hx4 : x % 4 = 3
      · exact descent_step hy hxy hx4 h1 h2
      · exact descent_step hy hxy.neg_left (by omega : (-x) % 4 = 3)
          (by simpa only [neg_sq] using h1) (by simpa only [neg_sq] using h2)
    obtain ⟨x', y', z', t', hy', hlt, hx', hxy', h1', h2'⟩ := hs
    have hlt' : y'.natAbs < N := by
      rw [← hN]
      apply Int.ofNat_lt.mp
      simpa only [Int.natAbs_of_nonneg (le_of_lt hy'),
        Int.natAbs_of_nonneg (le_of_lt hy)] using hlt
    exact ih y'.natAbs hlt' x' y' z' t' hy' hxy' hx' h1' h2' rfl

/-- Euler's simultaneous-Pythagorean-forms obstruction.  No coprimality
hypothesis is required. -/
theorem no_concordant_forms {x y z t : ℤ} (hx : 0 < x) (hy : 0 < y)
    (h1 : x ^ 2 + y ^ 2 = z ^ 2) (h2 : x ^ 2 + 4 * y ^ 2 = t ^ 2) : False := by
  have hgcd : 0 < Int.gcd x y := Nat.pos_of_ne_zero (fun h =>
    (ne_of_gt hx) (Int.gcd_eq_zero_iff.mp h).1)
  obtain ⟨g, u, v, hg, huv, hxu, hyv⟩ := Int.exists_gcd_one' hgcd
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have hu : 0 < u := (mul_pos_iff_of_pos_right hg').mp (by rw [← hxu]; exact hx)
  have hv : 0 < v := (mul_pos_iff_of_pos_right hg').mp (by rw [← hyv]; exact hy)
  have hgz : (g : ℤ) ∣ z := by
    apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [← h1, hxu, hyv]
    exact ⟨u ^ 2 + v ^ 2, by ring⟩
  have hgt : (g : ℤ) ∣ t := by
    apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [← h2, hxu, hyv]
    exact ⟨u ^ 2 + 4 * v ^ 2, by ring⟩
  obtain ⟨w, hzw⟩ := hgz
  obtain ⟨s, hts⟩ := hgt
  have h1' : u ^ 2 + v ^ 2 = w ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hg'))
    rw [hxu, hyv, hzw] at h1
    linear_combination h1
  have h2' : u ^ 2 + 4 * v ^ 2 = s ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hg'))
    rw [hxu, hyv, hts] at h2
    linear_combination h2
  have ht : PythagoreanTriple u v w := by simpa only [PythagoreanTriple, ← sq] using h1'
  have huv' := Int.isCoprime_iff_gcd_eq_one.mpr huv
  rcases ht.even_odd_of_coprime huv with ⟨hu2, hv2⟩ | ⟨hu2, _⟩
  · obtain ⟨a, hua⟩ := Int.dvd_of_emod_eq_zero hu2
    have ha : 0 < a := by omega
    have hs2 : (2 : ℤ) ∣ s := by
      apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      rw [← h2', hua]
      exact ⟨a ^ 2 + v ^ 2, by ring⟩
    obtain ⟨b, hsb⟩ := hs2
    have hva : IsCoprime v a := huv'.symm.of_isCoprime_of_dvd_right
      (show a ∣ u from ⟨2, by rw [hua]; ring⟩)
    apply no_primitive_odd ha hva hv2 (z := b) (t := w)
    · rw [hua, hsb] at h2'
      nlinarith only [h2']
    · rw [hua] at h1'
      nlinarith only [h1']
  · exact no_primitive_odd hv huv' hu2 h1' h2'

/-- The direct four-factor theorem over the integers.  The square root may
have either sign, and there is no gcd hypothesis. -/
theorem four_term_not_square_int {n d : ℤ} (hn : 0 < n) (hd : 0 < d) (q : ℤ) :
    n * (n + d) * (n + 2 * d) * (n + 3 * d) ≠ q ^ 2 := by
  intro heq
  let A := n ^ 2 + 3 * n * d + d ^ 2
  let B := A + |q|
  let H := 2 * n + 3 * d
  have hA : A ^ 2 = q ^ 2 + d ^ 4 := by
    dsimp [A]
    linear_combination heq
  have hB : B ^ 2 + d ^ 4 = 2 * A * B := by
    dsimp [B]
    nlinarith only [hA, sq_abs q]
  have hH : H ^ 2 = 4 * A + 5 * d ^ 2 := by dsimp [H, A]; ring
  have hBd : d ^ 2 < B := by
    dsimp [B, A]
    nlinarith only [sq_pos_of_pos hn, mul_pos hn hd, abs_nonneg q]
  have hBpos : 0 < B := lt_of_le_of_lt (sq_nonneg d) hBd
  have hX : 0 < B ^ 2 - d ^ 4 := by
    nlinarith only [mul_pos (sub_pos.mpr hBd)
      (show 0 < B + d ^ 2 by positivity)]
  have hY : 0 < B * H * d := by dsimp [H]; positivity
  apply no_concordant_forms hX hY
    (z := B ^ 2 + B * d ^ 2 + d ^ 4) (t := B ^ 2 + 4 * B * d ^ 2 + d ^ 4)
  · linear_combination (-2 * B * d ^ 2) * hB + (B ^ 2 * d ^ 2) * hH
  · linear_combination (-8 * B * d ^ 2) * hB + (4 * B ^ 2 * d ^ 2) * hH

/-- **Euler's four-term product theorem.**  The product of four positive,
nonconstant arithmetic-progression terms is not a square.  Coprimality is
not assumed, and this excludes every natural square root, including zero. -/
theorem four_term_not_square {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (q : ℕ) :
    n * (n + d) * (n + 2 * d) * (n + 3 * d) ≠ q ^ 2 := by
  intro h
  apply four_term_not_square_int (n := (n : ℤ)) (d := (d : ℤ))
    (by exact_mod_cast hn) (by exact_mod_cast hd) (q : ℤ)
  exact_mod_cast h

/-- Every even exponent reduces to the square case.  In fact this also
excludes exponent zero; no lower bound on the even exponent is needed. -/
theorem four_term_not_even_power {n d l : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hl : Even l) (q : ℕ) :
    n * (n + d) * (n + 2 * d) * (n + 3 * d) ≠ q ^ l := by
  obtain ⟨r, rfl⟩ := hl
  simpa only [← pow_mul, mul_two] using four_term_not_square hn hd (q ^ r)

/-- The direct existential nonexistence statement requested in the restricted case. -/
theorem no_positive_square_solution :
    ¬ ∃ n d q : ℕ, 0 < n ∧ 0 < d ∧ 0 < q ∧
      n * (n + d) * (n + 2 * d) * (n + 3 * d) = q ^ 2 := by
  rintro ⟨n, d, q, hn, hd, _, h⟩
  exact four_term_not_square hn hd q h

/-- Expanding the indexed length-four product. -/
lemma prod_range_four (n d : ℕ) :
    (∏ i ∈ Finset.range 4, (n + i * d)) =
      n * (n + d) * (n + 2 * d) * (n + 3 * d) := by
  simp [Finset.prod_range_succ]

/-- The indexed formulation, still without any gcd hypothesis. -/
theorem prod_range_four_not_even_power {n d l : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hl : Even l) (q : ℕ) : (∏ i ∈ Finset.range 4, (n + i * d)) ≠ q ^ l := by
  rw [prod_range_four]
  exact four_term_not_even_power hn hd hl q

/-- The square case in indexed-product form. -/
theorem prod_range_four_not_square {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (q : ℕ) :
    (∏ i ∈ Finset.range 4, (n + i * d)) ≠ q ^ 2 := by
  rw [prod_range_four]
  exact four_term_not_square hn hd q

end Erdos672.FourTerm

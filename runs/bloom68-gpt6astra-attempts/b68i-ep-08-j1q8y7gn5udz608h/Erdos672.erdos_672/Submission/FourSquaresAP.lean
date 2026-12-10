import Mathlib

/-!
# Four rational squares in arithmetic progression

An elementary descent through the simultaneous-square equations
`x² + y² = z²`, `x² + 4 y² = w²`.

The descent is adapted from Alf van der Poorten, *Fermat's Four Squares
Theorem*, arXiv:0712.3850.  All arithmetic steps, including the coprimality
and sign issues in the descent, are proved here.
-/

namespace FourSquaresAP

private lemma three_dvd_of_dvd_sq_add_sq {u v : ℤ}
    (h : 3 ∣ u ^ 2 + v ^ 2) : 3 ∣ u ∧ 3 ∣ v := by
  have hmod := Int.emod_eq_zero_of_dvd h
  have hu : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  have hv : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;>
    norm_num [sq, Int.add_emod, Int.mul_emod, hu, hv] at hmod
  exact ⟨Int.dvd_of_emod_eq_zero hu, Int.dvd_of_emod_eq_zero hv⟩

private lemma coprime_three_sq_add_sq {u v : ℤ} (h : IsCoprime u v) :
    IsCoprime (3 : ℤ) (u ^ 2 + v ^ 2) := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  change Nat.Coprime 3 _
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨hu, hv⟩ := three_dvd_of_dvd_sq_add_sq (Int.natCast_dvd.mpr hd)
  have := h.isUnit_of_dvd' hu hv
  norm_num [Int.isUnit_iff] at this

private lemma coprime_two_of_odd {u : ℤ} (h : u % 2 = 1) :
    IsCoprime (2 : ℤ) u := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  change Nat.Coprime 2 _
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro hd
  have := Int.emod_eq_zero_of_dvd (Int.natCast_dvd.mpr hd)
  omega

private lemma coprime_forms {a d : ℤ} (h : IsCoprime (2 * a) d) :
    IsCoprime (4 * a ^ 2 + d ^ 2) (16 * a ^ 2 + d ^ 2) := by
  have h₁ : IsCoprime ((2 * a) ^ 2 + d ^ 2) (2 * a) :=
    Int.isCoprime_of_sq_sum h.symm
  have h₃ := (coprime_three_sq_add_sq h).symm
  have hh := (h₃.mul_right (h₁.pow_right (n := 2))).add_mul_right_right 1
  have e₁ : (2 * a) ^ 2 + d ^ 2 = 4 * a ^ 2 + d ^ 2 := by ring
  have e₂ : 3 * (2 * a) ^ 2 + 1 * ((2 * a) ^ 2 + d ^ 2) = 16 * a ^ 2 + d ^ 2 := by ring
  rwa [e₂, e₁] at hh

private lemma coprime_square_ratio {b c X Y : ℤ}
    (hbc : IsCoprime b c) (hXY : IsCoprime X Y) (hX : 0 < X)
    (hc : c ≠ 0) (heq : b ^ 2 * X = c ^ 2 * Y) :
    X = c ^ 2 ∧ Y = b ^ 2 := by
  have hd : c ^ 2 ∣ X := hbc.symm.pow.dvd_of_dvd_mul_left (by
    rw [heq]
    exact dvd_mul_right _ _)
  obtain ⟨k, hk⟩ := hd
  have hY : Y = b ^ 2 * k := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    calc
      c ^ 2 * Y = b ^ 2 * X := heq.symm
      _ = c ^ 2 * (b ^ 2 * k) := by rw [hk]; ring
  have hkpos : 0 < k := (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hc)).mp (hk ▸ hX)
  have hku : IsUnit k := hXY.isUnit_of_dvd'
    ⟨c ^ 2, by rw [hk]; ring⟩ ⟨b ^ 2, by rw [hY]; ring⟩
  have hk1 : k = 1 := by
    rcases Int.isUnit_iff.mp hku with hk1 | hk1
    · exact hk1
    · omega
  simpa [hk1] using And.intro hk hY

private lemma odd_sq_mod_four {u : ℤ} (h : u % 2 = 1) : u ^ 2 % 4 = 1 := by
  have hu : u % 4 = 1 ∨ u % 4 = 3 := by omega
  rcases hu with hu | hu <;> norm_num [sq, Int.mul_emod, hu]

private lemma same_sign_of_odd {r s n v : ℤ} (hn : n % 2 = 1) (hv : v % 2 = 1)
    (h : (4 * r ^ 2 - n ^ 2) ^ 2 = (16 * s ^ 2 - v ^ 2) ^ 2) :
    4 * r ^ 2 - n ^ 2 = 16 * s ^ 2 - v ^ 2 := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h | h
  · exact h
  · have hh : n ^ 2 + v ^ 2 = 4 * (r ^ 2 + 4 * s ^ 2) := by linarith
    have hm := congrArg (fun t : ℤ => t % 4) hh
    rw [Int.add_emod, odd_sq_mod_four hn, odd_sq_mod_four hv] at hm
    norm_num [Int.mul_emod] at hm

private lemma factor_cross {r s n v : ℤ}
    (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (heq : r * n = s * v) (hcop : IsCoprime (2 * r) n) :
    ∃ a b c d : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      r = a * b ∧ s = a * c ∧ n = c * d ∧ v = b * d ∧
      IsCoprime b c ∧ IsCoprime (2 * a) d := by
  obtain ⟨g, b, c, hg, hbc, hrb, hsc⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_iff.mpr (Or.inl (ne_of_gt hr)))
  have hgpos : 0 < (g : ℤ) := by exact_mod_cast hg
  have hb : 0 < b := (mul_pos_iff_of_pos_right hgpos).mp (hrb ▸ hr)
  have hc : 0 < c := (mul_pos_iff_of_pos_right hgpos).mp (hsc ▸ hs)
  have hbc' : IsCoprime b c := Int.isCoprime_iff_gcd_eq_one.mpr hbc
  have heq' : b * n = c * v := by
    apply mul_left_cancel₀ (ne_of_gt hgpos)
    calc
      (g : ℤ) * (b * n) = r * n := by rw [hrb]; ring
      _ = s * v := heq
      _ = (g : ℤ) * (c * v) := by rw [hsc]; ring
  have hcn : c ∣ n := hbc'.symm.dvd_of_dvd_mul_left (by
    rw [heq']; exact dvd_mul_right _ _)
  obtain ⟨d, hnd⟩ := hcn
  have hd : 0 < d := (mul_pos_iff_of_pos_left hc).mp (hnd ▸ hn)
  have hvd : v = b * d := by
    apply mul_left_cancel₀ (ne_of_gt hc)
    calc
      c * v = b * n := heq'.symm
      _ = c * (b * d) := by rw [hnd]; ring
  refine ⟨g, b, c, d, hgpos, hb, hc, hd, ?_, ?_, hnd, hvd, hbc', ?_⟩
  · rw [hrb]; ring
  · rw [hsc]; ring
  · exact hcop.mono ⟨b, by rw [hrb]; ring⟩ ⟨c, by rw [hnd]; ring⟩

private lemma primitive_parameters {x y z : ℤ}
    (hx : x % 2 = 1) (hy : 0 < y) (hcop : IsCoprime x y)
    (heq : x ^ 2 + y ^ 2 = z ^ 2) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u % 2 = 0 ∧ v % 2 = 1 ∧
      IsCoprime u v ∧ y = 2 * u * v ∧ x ^ 2 = (u ^ 2 - v ^ 2) ^ 2 := by
  have hz : z ≠ 0 := by
    intro hz
    rw [hz] at heq
    nlinarith [sq_nonneg x, sq_pos_of_pos hy]
  have ht : PythagoreanTriple x y |z| := by
    dsimp [PythagoreanTriple]
    nlinarith [sq_abs z]
  obtain ⟨m, n, hxm, hym, _, hmn, hpar, hm⟩ :=
    ht.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hcop) hx (abs_pos.mpr hz)
  have hmp : 0 < m := by
    have hm0 : m ≠ 0 := by intro hm0; rw [hm0] at hym; simp at hym; omega
    omega
  have hnp : 0 < n := (mul_pos_iff_of_pos_left (by positivity : 0 < 2 * m)).mp
    (hym ▸ hy)
  rcases hpar with ⟨hm2, hn2⟩ | ⟨hm2, hn2⟩
  · refine ⟨m, n, hmp, hnp, hm2, hn2, Int.isCoprime_iff_gcd_eq_one.mpr hmn,
      hym, ?_⟩
    rw [hxm]
  · refine ⟨n, m, hnp, hmp, hn2, hm2,
      (Int.isCoprime_iff_gcd_eq_one.mpr hmn).symm, ?_, ?_⟩
    · rw [hym]; ring
    · rw [hxm]; ring

/-! The descent uses the positive integer `x*y` as its height.  This also
handles normalization and interchange of the two legs without a separate
primitive-solution existence theorem. -/

private def Concordant (x y : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ ∃ z w : ℤ, x ^ 2 + y ^ 2 = z ^ 2 ∧ x ^ 2 + 4 * y ^ 2 = w ^ 2

private def Minimal (x y : ℤ) : Prop :=
  Concordant x y ∧ ∀ u v : ℤ, Concordant u v → x * y ≤ u * v

private lemma exists_minimal {x y : ℤ} (h : Concordant x y) :
    ∃ u v : ℤ, Minimal u v := by
  classical
  have hex : ∃ n : ℕ, ∃ u v : ℤ, Concordant u v ∧ n = (u * v).natAbs :=
    ⟨(x * y).natAbs, x, y, h, rfl⟩
  obtain ⟨u, v, huv, hn⟩ := Nat.find_spec hex
  refine ⟨u, v, huv, ?_⟩
  intro a b hab
  have hle : (u * v).natAbs ≤ (a * b).natAbs := by
    rw [← hn]
    exact Nat.find_min' hex ⟨a, b, hab, rfl⟩
  have hle' : ((u * v).natAbs : ℤ) ≤ ((a * b).natAbs : ℤ) := by exact_mod_cast hle
  simpa only [Int.natCast_natAbs, abs_of_pos (mul_pos huv.1 huv.2.1),
    abs_of_pos (mul_pos hab.1 hab.2.1)] using hle'

private lemma divide_concordant {x y p : ℤ} (h : Concordant x y) (hp : 0 < p)
    (hpx : p ∣ x) (hpy : p ∣ y) :
    ∃ u v : ℤ, Concordant u v ∧ x = p * u ∧ y = p * v := by
  obtain ⟨u, hu⟩ := hpx
  obtain ⟨v, hv⟩ := hpy
  obtain ⟨z, w, hz, hw⟩ := h.2.2
  have hpz : p ∣ z := by
    apply (Int.pow_dvd_pow_iff two_ne_zero).mp
    rw [← hz, hu, hv]
    exact ⟨u ^ 2 + v ^ 2, by ring⟩
  have hpw : p ∣ w := by
    apply (Int.pow_dvd_pow_iff two_ne_zero).mp
    rw [← hw, hu, hv]
    exact ⟨u ^ 2 + 4 * v ^ 2, by ring⟩
  obtain ⟨z', hz'⟩ := hpz
  obtain ⟨w', hw'⟩ := hpw
  refine ⟨u, v, ⟨?_, ?_, z', w', ?_, ?_⟩, hu, hv⟩
  · exact (mul_pos_iff_of_pos_left hp).mp (hu ▸ h.1)
  · exact (mul_pos_iff_of_pos_left hp).mp (hv ▸ h.2.1)
  · apply mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hp))
    rw [hu, hv, hz'] at hz
    linear_combination hz
  · apply mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hp))
    rw [hu, hv, hw'] at hw
    linear_combination hw

private lemma minimal_coprime {x y : ℤ} (h : Minimal x y) : IsCoprime x y := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  by_contra hcp
  obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcp
  have hp1 : 1 < (p : ℤ) := by exact_mod_cast hp.one_lt
  obtain ⟨u, v, huv, hu, hv⟩ := divide_concordant h.1 (by omega : 0 < (p : ℤ))
    (Int.natCast_dvd.mpr hpx) (Int.natCast_dvd.mpr hpy)
  have hprod : 0 < u * v := mul_pos huv.1 huv.2.1
  have hpp : 1 < (p : ℤ) ^ 2 := by nlinarith
  have hlt : u * v < x * y := by
    rw [hu, hv]
    calc
      u * v < (p : ℤ) ^ 2 * (u * v) := lt_mul_of_one_lt_left hprod hpp
      _ = ((p : ℤ) * u) * ((p : ℤ) * v) := by ring
  have := h.2 u v huv
  omega

private lemma minimal_odd {x y : ℤ} (h : Minimal x y) : x % 2 = 1 := by
  obtain ⟨z, w, hz, hw⟩ := h.1.2.2
  have ht : PythagoreanTriple x y z := by dsimp [PythagoreanTriple]; nlinarith only [hz]
  rcases ht.even_odd_of_coprime (Int.isCoprime_iff_gcd_eq_one.mp (minimal_coprime h)) with
    ⟨hx, _⟩ | ⟨hx, _⟩
  · obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero hx
    have hwu : (2 : ℤ) ∣ w := by
      apply Int.Prime.dvd_pow' Nat.prime_two
      rw [← hw, hu]
      exact ⟨2 * (u ^ 2 + y ^ 2), by ring⟩
    obtain ⟨v, hv⟩ := hwu
    have hu0 : 0 < u := by have := h.1.1; rw [hu] at this; omega
    have hnew : Concordant y u := by
      refine ⟨h.1.2.1, hu0, v, z, ?_, ?_⟩
      · rw [hu, hv] at hw
        nlinarith only [hw]
      · rw [hu] at hz
        nlinarith only [hz]
    have hle := h.2 y u hnew
    rw [hu] at hle
    nlinarith [mul_pos hu0 h.1.2.1]
  · exact hx

private lemma not_minimal {x y : ℤ} (h : Minimal x y) : False := by
  have hcop := minimal_coprime h
  have hxodd := minimal_odd h
  obtain ⟨z, w, hz, hw⟩ := h.1.2.2
  obtain ⟨u, n, hu, hn, hue, hno, hun, hyun, hxu⟩ :=
    primitive_parameters hxodd h.1.2.1 hcop hz
  have hcop₂ : IsCoprime x (2 * y) := (coprime_two_of_odd hxodd).symm.mul_right hcop
  have hw₂ : x ^ 2 + (2 * y) ^ 2 = w ^ 2 := by nlinarith only [hw]
  obtain ⟨U, v, hU, hv, _, hvo, _, hyUv, hxU⟩ :=
    primitive_parameters hxodd (by have := h.1.2.1; omega) hcop₂ hw₂
  obtain ⟨r, hur⟩ := Int.dvd_of_emod_eq_zero hue
  have hr : 0 < r := by rw [hur] at hu; omega
  have h4y : (4 : ℤ) ∣ y := ⟨r * n, by rw [hyun, hur]; ring⟩
  have hyUv' : y = U * v := by linarith only [hyUv]
  have h4v : IsCoprime (4 : ℤ) v := by
    convert (coprime_two_of_odd hvo).pow_left (m := 2) using 1; norm_num
  have h4U : (4 : ℤ) ∣ U := h4v.dvd_of_dvd_mul_right (hyUv' ▸ h4y)
  obtain ⟨s, hUs⟩ := h4U
  have hs : 0 < s := by rw [hUs] at hU; omega
  have hrs : r * n = s * v := by
    rw [hur] at hyun
    rw [hUs] at hyUv'
    nlinarith only [hyun, hyUv']
  have hsign : 4 * r ^ 2 - n ^ 2 = 16 * s ^ 2 - v ^ 2 := by
    apply same_sign_of_odd hno hvo
    rw [hur] at hxu
    rw [hUs] at hxU
    nlinarith only [hxu, hxU]
  have hrn : IsCoprime (2 * r) n := hur ▸ hun
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hrab, hsac, hncd, hvbd, hbc, had⟩ :=
    factor_cross hr hs hn hrs hrn
  have hforms : b ^ 2 * (4 * a ^ 2 + d ^ 2) = c ^ 2 * (16 * a ^ 2 + d ^ 2) := by
    rw [hrab, hsac, hncd, hvbd] at hsign
    linear_combination hsign
  obtain ⟨hsmall, hlarge⟩ := coprime_square_ratio hbc (coprime_forms had)
    (by positivity : 0 < 4 * a ^ 2 + d ^ 2) (ne_of_gt hc) hforms
  have hnew : Concordant d (2 * a) := by
    refine ⟨hd, by positivity, c, b, ?_, ?_⟩
    · nlinarith only [hsmall]
    · nlinarith only [hlarge]
  have hbc1 : 1 ≤ b * c := one_le_mul_of_one_le_of_one_le (by omega) (by omega)
  have hx1 : 1 ≤ x := by have := h.1.1; omega
  have hcoef : 1 < 2 * x * (b * c) := by
    have := one_le_mul_of_one_le_of_one_le hx1 hbc1
    nlinarith only [this]
  have hxy : x * y = (2 * x * (b * c)) * (d * (2 * a)) := by
    rw [hyun, hur, hrab, hncd]
    ring
  have hlt : d * (2 * a) < x * y := by
    rw [hxy]
    exact lt_mul_of_one_lt_left (by positivity) hcoef
  have := h.2 d (2 * a) hnew
  omega

/-- Euler's simultaneous-square obstruction over the integers. -/
theorem concordant_int (x y z w : ℤ)
    (hz : x ^ 2 + y ^ 2 = z ^ 2) (hw : x ^ 2 + 4 * y ^ 2 = w ^ 2) :
    x = 0 ∨ y = 0 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  by_cases hy : y = 0
  · exact Or.inr hy
  exfalso
  have h : Concordant |x| |y| := by
    refine ⟨abs_pos.mpr hx, abs_pos.mpr hy, z, w, ?_, ?_⟩
    · simpa only [sq_abs] using hz
    · simpa only [sq_abs] using hw
  obtain ⟨u, v, huv⟩ := exists_minimal h
  exact not_minimal huv

/-- The simultaneous-square obstruction over the rationals, obtained by
clearing a common denominator. -/
theorem concordant_rat (x y z w : ℚ)
    (hz : x ^ 2 + y ^ 2 = z ^ 2) (hw : x ^ 2 + 4 * y ^ 2 = w ^ 2) :
    x = 0 ∨ y = 0 := by
  obtain ⟨⟨k, hk⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (![x, y, z, w] : Fin 4 → ℚ)
  obtain ⟨X, hX⟩ := h 0
  obtain ⟨Y, hY⟩ := h 1
  obtain ⟨Z, hZ⟩ := h 2
  obtain ⟨W, hW⟩ := h 3
  simp only [Algebra.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, eq_intCast] at hX hY hZ hW
  have hk0 : (k : ℚ) ≠ 0 := by
    exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp hk)
  have hz' : X ^ 2 + Y ^ 2 = Z ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hX, hY, hZ]
    linear_combination (k : ℚ) ^ 2 * hz
  have hw' : X ^ 2 + 4 * Y ^ 2 = W ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hX, hY, hW]
    linear_combination (k : ℚ) ^ 2 * hw
  rcases concordant_int X Y Z W hz' hw' with hX0 | hY0
  · left
    have hzero : (k : ℚ) * x = 0 := by rw [← hX, hX0]; rfl
    exact (mul_eq_zero.mp hzero).resolve_left hk0
  · right
    have hzero : (k : ℚ) * y = 0 := by rw [← hY, hY0]; rfl
    exact (mul_eq_zero.mp hzero).resolve_left hk0

/-- A polynomial bridge from four AP squares to the two simultaneous
Pythagorean equations.  No elliptic-curve results are needed. -/
theorem ap_to_concordant {a b c d : ℚ}
    (h₁ : a ^ 2 + c ^ 2 = 2 * b ^ 2) (h₂ : b ^ 2 + d ^ 2 = 2 * c ^ 2) :
    (a ^ 4 - d ^ 4) ^ 2 + (3 * a * b * c * d) ^ 2 =
      (a ^ 4 + a ^ 2 * d ^ 2 + d ^ 4) ^ 2 ∧
    (a ^ 4 - d ^ 4) ^ 2 + 4 * (3 * a * b * c * d) ^ 2 =
      (a ^ 4 + 4 * a ^ 2 * d ^ 2 + d ^ 4) ^ 2 := by
  have hb : 3 * b ^ 2 = 2 * a ^ 2 + d ^ 2 := by linarith
  have hc : 3 * c ^ 2 = a ^ 2 + 2 * d ^ 2 := by linarith
  have hbc : 9 * b ^ 2 * c ^ 2 = (2 * a ^ 2 + d ^ 2) * (a ^ 2 + 2 * d ^ 2) := by
    rw [show 9 * b ^ 2 * c ^ 2 = (3 * b ^ 2) * (3 * c ^ 2) by ring, hb, hc]
  constructor
  · linear_combination a ^ 2 * d ^ 2 * hbc
  · linear_combination 4 * a ^ 2 * d ^ 2 * hbc

/-- **Fermat's four squares theorem over `ℚ`.**
Four rational squares in arithmetic progression have zero common difference.
There are no sign, nonzero, or primitivity hypotheses on the square roots. -/
theorem four_squares_ap_rat {a b c d : ℚ}
    (h₁ : a ^ 2 + c ^ 2 = 2 * b ^ 2) (h₂ : b ^ 2 + d ^ 2 = 2 * c ^ 2) :
    a ^ 2 = b ^ 2 := by
  obtain ⟨hz, hw⟩ := ap_to_concordant h₁ h₂
  rcases concordant_rat _ _ _ _ hz hw with heq | hzero
  · have had : a ^ 2 = d ^ 2 := (sq_eq_sq₀ (sq_nonneg a) (sq_nonneg d)).mp
      (by nlinarith only [heq])
    linarith
  · have hprod : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := by
      simpa [mul_eq_zero, or_assoc] using hzero
    rcases hprod with ha | hb | hc | hd
    · subst a
      have hz' : b ^ 2 + c ^ 2 = d ^ 2 := by nlinarith only [h₁, h₂]
      have hw' : b ^ 2 + 4 * c ^ 2 = (3 * b) ^ 2 := by nlinarith only [h₁]
      rcases concordant_rat b c d (3 * b) hz' hw' with hb | hc
      · simp [hb]
      · nlinarith only [h₁, hc]
    · subst b
      nlinarith [sq_nonneg a, sq_nonneg c]
    · subst c
      nlinarith [sq_nonneg b, sq_nonneg d]
    · subst d
      have hz' : c ^ 2 + b ^ 2 = a ^ 2 := by nlinarith only [h₁, h₂]
      have hw' : c ^ 2 + 4 * b ^ 2 = (3 * c) ^ 2 := by nlinarith only [h₂]
      rcases concordant_rat c b a (3 * c) hz' hw' with hc | hb
      · nlinarith only [h₁, h₂, hc]
      · nlinarith only [h₁, h₂, hb]

/-- All four squares are equal, not just the first two. -/
theorem four_squares_ap_rat_all {a b c d : ℚ}
    (h₁ : a ^ 2 + c ^ 2 = 2 * b ^ 2) (h₂ : b ^ 2 + d ^ 2 = 2 * c ^ 2) :
    a ^ 2 = b ^ 2 ∧ b ^ 2 = c ^ 2 ∧ c ^ 2 = d ^ 2 := by
  have hab := four_squares_ap_rat h₁ h₂
  exact ⟨hab, by linarith, by linarith⟩

/-- The integer version, with no positivity or primitivity assumptions. -/
theorem four_squares_ap_int {a b c d : ℤ}
    (h₁ : a ^ 2 + c ^ 2 = 2 * b ^ 2) (h₂ : b ^ 2 + d ^ 2 = 2 * c ^ 2) :
    a ^ 2 = b ^ 2 := by
  have h₁' : (a : ℚ) ^ 2 + (c : ℚ) ^ 2 = 2 * (b : ℚ) ^ 2 := by exact_mod_cast h₁
  have h₂' : (b : ℚ) ^ 2 + (d : ℚ) ^ 2 = 2 * (c : ℚ) ^ 2 := by exact_mod_cast h₂
  exact_mod_cast four_squares_ap_rat h₁' h₂'

/-- A convenient form with an explicit common difference. -/
theorem common_difference_eq_zero {a b c d r : ℚ}
    (hb : b ^ 2 = a ^ 2 + r) (hc : c ^ 2 = a ^ 2 + 2 * r)
    (hd : d ^ 2 = a ^ 2 + 3 * r) : r = 0 := by
  have h := four_squares_ap_rat (by linarith : a ^ 2 + c ^ 2 = 2 * b ^ 2)
    (by linarith : b ^ 2 + d ^ 2 = 2 * c ^ 2)
  linarith

end FourSquaresAP


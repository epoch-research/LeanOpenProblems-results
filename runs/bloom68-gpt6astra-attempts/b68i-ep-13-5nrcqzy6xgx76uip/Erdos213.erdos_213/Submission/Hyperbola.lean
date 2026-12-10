import Submission.FiniteCases

/-!
# A twisted-hyperbola criterion for Erdős problem 213

This module proves a sufficient arithmetic criterion, not the existence of the
arithmetic data for arbitrarily large cardinalities. The intended points are
`(t, sqrt q / t)`, with `q` a positive nonsquare rational. Pairwise rational
squares `(tᵢ * tⱼ)^2 + q` give rational distances; a common positive dilation
makes all of those distances integers.

The rational-coordinate certificate below is independent of the hyperbola
construction. Only the distances, not the coordinates, need to be made integral.
The resulting predicate is exactly `Erdos213Finite.GoodConfig`.
-/

open EuclideanGeometry Erdos213Finite

namespace Erdos213Hyperbola

/-- Uniform dilation of a pair of coefficients. -/
def dilate {R : Type*} [CommRing R] (L : R) (a : R × R) : R × R :=
  (L * a.1, L * a.2)

/-- Uniform dilation multiplies the signed area by its square. -/
theorem area_dilate {R : Type*} [CommRing R] (L : R) (a b c : R × R) :
    area (dilate L a) (dilate L b) (dilate L c) = L ^ 2 * area a b c := by
  simp only [area, dilate]
  ring

/-- Uniform dilation multiplies the circle determinant by its fourth power. -/
theorem circleDet_dilate {R : Type*} [CommRing R]
    (q L : R) (a b c d : R × R) :
    circleDet q (dilate L a) (dilate L b) (dilate L c) (dilate L d) =
      L ^ 4 * circleDet q a b c d := by
  simp only [circleDet, liftNorm, dilate]
  ring

/-- The point with rational coefficients `(a.x, s * a.y)`. -/
noncomputable def rationalPoint (s : ℝ) (a : ℚ × ℚ) : ℝ² :=
  WithLp.toLp 2 ![(a.1 : ℝ), (a.2 : ℝ) * s]

@[simp] theorem rationalPoint_zero (s : ℝ) (a : ℚ × ℚ) :
    rationalPoint s a 0 = (a.1 : ℝ) := rfl

@[simp] theorem rationalPoint_one (s : ℝ) (a : ℚ × ℚ) :
    rationalPoint s a 1 = (a.2 : ℝ) * s := rfl

/-- A rational area certificate rules out collinearity. -/
theorem not_collinear_of_rational_area (s : ℝ) (hs : s ≠ 0) (a b c : ℚ × ℚ)
    (harea : area a b c ≠ 0) :
    ¬ Collinear ℝ ({rationalPoint s a, rationalPoint s b, rationalPoint s c} : Set ℝ²) := by
  intro h
  have hcross := cross_eq_zero_of_collinear _ _ _ h
  simp only [rationalPoint_zero, rationalPoint_one] at hcross
  have hmul : ((area a b c : ℚ) : ℝ) * s = 0 := by
    calc
      _ = ((b.1 : ℝ) - a.1) * ((c.2 : ℝ) * s - (a.2 : ℝ) * s) -
          ((b.2 : ℝ) * s - (a.2 : ℝ) * s) * ((c.1 : ℝ) - a.1) := by
        simp only [area, Rat.cast_sub, Rat.cast_mul]
        ring
      _ = 0 := hcross
  exact harea (Rat.cast_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hs))

/-- A circle gives a linear equation in the lifted rational coordinates. -/
theorem rational_liftNorm_eq_of_dist (s : ℝ) (q : ℚ) (hs : s ^ 2 = (q : ℝ))
    (a : ℚ × ℚ) (o : ℝ²) (r : ℝ) (h : dist (rationalPoint s a) o = r) :
    liftNorm (q : ℝ) ((a.1 : ℝ), (a.2 : ℝ)) =
      (2 * o 0) * (a.1 : ℝ) + (2 * o 1 * s) * (a.2 : ℝ) +
        (r ^ 2 - (o 0) ^ 2 - (o 1) ^ 2) := by
  have heq := plane_dist_sq (rationalPoint s a) o
  rw [h] at heq
  simp only [rationalPoint_zero, rationalPoint_one] at heq
  dsimp only [liftNorm]
  rw [← hs]
  nlinarith [heq]

/-- A nonzero rational circle determinant rules out cosphericity. -/
theorem not_cospherical_of_rational_circleDet (s : ℝ) (q : ℚ)
    (hs : s ^ 2 = (q : ℝ)) (a b c d : ℚ × ℚ)
    (hdet : circleDet q a b c d ≠ 0) :
    ¬ Cospherical ({rationalPoint s a, rationalPoint s b,
      rationalPoint s c, rationalPoint s d} : Set ℝ²) := by
  rintro ⟨o, r, h⟩
  have hd := circleDet_eq_zero_of_lift (q : ℝ)
    ((a.1 : ℝ), (a.2 : ℝ)) ((b.1 : ℝ), (b.2 : ℝ))
    ((c.1 : ℝ), (c.2 : ℝ)) ((d.1 : ℝ), (d.2 : ℝ))
    (2 * o 0) (2 * o 1 * s) (r ^ 2 - (o 0) ^ 2 - (o 1) ^ 2)
    (rational_liftNorm_eq_of_dist s q hs a o r (h _ (by simp)))
    (rational_liftNorm_eq_of_dist s q hs b o r (h _ (by simp)))
    (rational_liftNorm_eq_of_dist s q hs c o r (h _ (by simp)))
    (rational_liftNorm_eq_of_dist s q hs d o r (h _ (by simp)))
  apply hdet
  dsimp only [circleDet, liftNorm] at hd ⊢
  exact_mod_cast hd

/-- Squared-distance arithmetic with rational coefficients determines the distance. -/
theorem dist_eq_of_rational_sq (s : ℝ) (q : ℚ) (hs : s ^ 2 = (q : ℝ))
    (a b : ℚ × ℚ) (m : ℚ) (hm : 0 ≤ m)
    (heq : (a.1 - b.1) ^ 2 + q * (a.2 - b.2) ^ 2 = m ^ 2) :
    dist (rationalPoint s a) (rationalPoint s b) = (m : ℝ) := by
  apply (sq_eq_sq₀ dist_nonneg (by exact_mod_cast hm)).mp
  rw [plane_dist_sq]
  simp only [rationalPoint_zero, rationalPoint_one]
  calc
    _ = ((a.1 : ℝ) - (b.1 : ℝ)) ^ 2 +
        (q : ℝ) * ((a.2 : ℝ) - (b.2 : ℝ)) ^ 2 := by
      rw [← hs]
      ring
    _ = (m : ℝ) ^ 2 := by exact_mod_cast heq

/-- A finite family of rationals has a common positive integral denominator. -/
theorem exists_pos_nat_integer_multiples {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∃ L : ℕ, 0 < L ∧ ∀ i, ∃ z : ℤ, (L : ℚ) * f i = (z : ℚ) := by
  classical
  refine ⟨∏ i, (f i).den, Finset.prod_pos (fun i _ => (f i).den_pos), ?_⟩
  intro i
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j => (f j).den) (Finset.mem_univ i)
  refine ⟨(m : ℤ) * (f i).num, ?_⟩
  rw [hm, Nat.cast_mul]
  calc
    _ = (m : ℚ) * ((f i).den * f i) := by ring
    _ = _ := by simp

/-- A reusable rational-coordinate certificate. Its hypotheses are purely
arithmetic; clearing the finitely many distance denominators yields integral
distances while the area and circle determinant scale by nonzero powers. -/
theorem goodConfig_of_rational_certificate {n : ℕ} (q : ℚ) (hq : 0 < q)
    (c : Fin n → ℚ × ℚ) (d : Fin n → Fin n → ℚ)
    (hinj : Function.Injective (fun i => (c i).1))
    (hnonneg : ∀ i j, 0 ≤ d i j)
    (hsq : ∀ i j, ((c i).1 - (c j).1) ^ 2 + q * ((c i).2 - (c j).2) ^ 2 =
      (d i j) ^ 2)
    (harea : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → area (c i) (c j) (c k) ≠ 0)
    (hcircle : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      circleDet q (c i) (c j) (c k) (c l) ≠ 0) : GoodConfig n := by
  obtain ⟨L, hL, hint⟩ :=
    exists_pos_nat_integer_multiples (fun ij : Fin n × Fin n => d ij.1 ij.2)
  have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hL)
  let s : ℝ := Real.sqrt (q : ℝ)
  have hs : s ^ 2 = (q : ℝ) := Real.sq_sqrt (by exact_mod_cast hq.le)
  have hs0 : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hq))
  apply goodConfig_of_points (fun i => rationalPoint s (dilate (L : ℚ) (c i)))
  · intro i j h
    apply hinj
    apply mul_left_cancel₀ hLq
    have h0 := congrArg (fun p : ℝ² => p 0) h
    simp only [rationalPoint_zero, dilate] at h0
    exact_mod_cast h0
  · intro i j k hij hjk hik
    apply not_collinear_of_rational_area s hs0
    rw [area_dilate]
    exact mul_ne_zero (pow_ne_zero _ hLq) (harea i j k hij hjk hik)
  · intro i j k l hij hik hil hjk hjl hkl
    apply not_cospherical_of_rational_circleDet s q hs
    rw [circleDet_dilate]
    exact mul_ne_zero (pow_ne_zero _ hLq) (hcircle i j k l hij hik hil hjk hjl hkl)
  · intro i j
    obtain ⟨z, hz⟩ := hint (i, j)
    refine ⟨z, ?_⟩
    have hd := dist_eq_of_rational_sq s q hs
      (dilate (L : ℚ) (c i)) (dilate (L : ℚ) (c j)) ((L : ℚ) * d i j)
      (mul_nonneg (Nat.cast_nonneg L) (hnonneg i j)) (by
        dsimp only [dilate]
        calc
          _ = (L : ℚ) ^ 2 * (((c i).1 - (c j).1) ^ 2 +
              q * ((c i).2 - (c j).2) ^ 2) := by ring
          _ = _ := by rw [hsq]; ring)
    change (L : ℚ) * d i j = (z : ℚ) at hz
    rw [hz] at hd
    simpa only [Rat.cast_intCast] using hd.symm

/-- Rational coefficients of a point on the twisted hyperbola. -/
def hyperbolaCoeffs {K : Type*} [Field K] (t : K) : K × K := (t, 1 / t)

/-- The area of three hyperbola points factors as a Vandermonde product. -/
theorem area_hyperbola {K : Type*} [Field K] (a b c : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    area (hyperbolaCoeffs a) (hyperbolaCoeffs b) (hyperbolaCoeffs c) =
      (b - a) * (c - a) * (c - b) / (a * b * c) := by
  simp only [area, hyperbolaCoeffs]
  field_simp
  ring

/-- Three distinct nonzero hyperbola parameters have nonzero area. -/
theorem area_hyperbola_ne_zero {K : Type*} [Field K] (a b c : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    area (hyperbolaCoeffs a) (hyperbolaCoeffs b) (hyperbolaCoeffs c) ≠ 0 := by
  rw [area_hyperbola a b c ha hb hc]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm))
      (sub_ne_zero.mpr hbc.symm))
    (mul_ne_zero (mul_ne_zero ha hb) hc)

/-- The circle determinant is a Vandermonde product times the difference
between the product of the four parameters and `q`. -/
theorem circleDet_hyperbola {K : Type*} [Field K] (q a b c d : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    circleDet q (hyperbolaCoeffs a) (hyperbolaCoeffs b)
      (hyperbolaCoeffs c) (hyperbolaCoeffs d) =
      (b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c) *
        (a * b * c * d - q) / (a * b * c * d) ^ 2 := by
  simp only [circleDet, liftNorm, hyperbolaCoeffs]
  field_simp
  ring

/-- For distinct nonzero parameters, vanishing of the circle determinant is
exactly the equation that the four parameters have product `q`. -/
theorem circleDet_hyperbola_eq_zero_iff {K : Type*} [Field K] (q a b c d : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    circleDet q (hyperbolaCoeffs a) (hyperbolaCoeffs b)
      (hyperbolaCoeffs c) (hyperbolaCoeffs d) = 0 ↔ a * b * c * d = q := by
  rw [circleDet_hyperbola q a b c d ha hb hc hd]
  simp [ha, hb, hc, hd, sub_eq_zero, hab.symm, hac.symm, had.symm,
    hbc.symm, hbd.symm, hcd.symm]

/-- The squared-distance formula before taking square roots or absolute values. -/
theorem hyperbola_sq_dist {K : Type*} [Field K] (q a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (a - b) ^ 2 + q * (1 / a - 1 / b) ^ 2 =
      ((a - b) / (a * b)) ^ 2 * ((a * b) ^ 2 + q) := by
  field_simp
  ring

/-- The arithmetic obstruction to four points being on a circle: if `u * v = q`
and both `u² + q` and `v² + q` are rational squares, then positive `q` is itself
a rational square. The square root constructed in the proof is `u * s / r`. -/
theorem isSquare_of_pair_products (q u v : ℚ) (hq : 0 < q)
    (hu : IsSquare (u ^ 2 + q)) (hv : IsSquare (v ^ 2 + q)) (huv : u * v = q) :
    IsSquare q := by
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp hu
  obtain ⟨s, hs⟩ := (isSquare_iff_exists_sq _).mp hv
  have hr0 : r ≠ 0 := by
    intro h
    rw [h] at hr
    nlinarith [sq_nonneg u]
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨u * s / r, ?_⟩
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero 2 hr0)).mpr
  rw [mul_pow, ← hr, ← hs, ← huv]
  ring

/-- **Sufficient twisted-hyperbola criterion for Erdős problem 213.**
For a positive nonsquare rational `q`, any injective family of nonzero rational
parameters with all off-diagonal `(tᵢ * tⱼ)^2 + q` rational squares gives
`GoodConfig n`. Neither the existence of such data nor the full conjecture is
asserted here. Parameters may have either sign. -/
theorem goodConfig_of_twisted_hyperbola {n : ℕ} (q : ℚ) (hq : 0 < q)
    (hnonsquare : ¬ IsSquare q) (t : Fin n → ℚ)
    (ht : ∀ i, t i ≠ 0) (hinj : Function.Injective t)
    (hsquare : ∀ i j, i ≠ j → IsSquare ((t i * t j) ^ 2 + q)) : GoodConfig n := by
  classical
  let r (i j : Fin n) : ℚ :=
    if hij : i = j then 0
    else ((isSquare_iff_exists_sq _).mp (hsquare i j hij)).choose
  have hr : ∀ i j, i ≠ j → (t i * t j) ^ 2 + q = (r i j) ^ 2 := by
    intro i j hij
    simp only [r, dif_neg hij]
    exact ((isSquare_iff_exists_sq _).mp (hsquare i j hij)).choose_spec
  apply goodConfig_of_rational_certificate q hq (fun i => hyperbolaCoeffs (t i))
    (fun i j => |(t i - t j) / (t i * t j) * r i j|)
  · exact hinj
  · intro i j
    exact abs_nonneg _
  · intro i j
    dsimp only [hyperbolaCoeffs]
    by_cases hij : i = j
    · subst j
      simp
    · rw [sq_abs, mul_pow, ← hr i j hij]
      exact hyperbola_sq_dist q (t i) (t j) (ht i) (ht j)
  · intro i j k hij hjk hik
    exact area_hyperbola_ne_zero (t i) (t j) (t k) (ht i) (ht j) (ht k)
      (hinj.ne hij) (hinj.ne hik) (hinj.ne hjk)
  · intro i j k l hij hik hil hjk hjl hkl hdet
    have hprod := (circleDet_hyperbola_eq_zero_iff q (t i) (t j) (t k) (t l)
      (ht i) (ht j) (ht k) (ht l) (hinj.ne hij) (hinj.ne hik) (hinj.ne hil)
      (hinj.ne hjk) (hinj.ne hjl) (hinj.ne hkl)).mp hdet
    apply hnonsquare
    apply isSquare_of_pair_products q (t i * t j) (t k * t l) hq
      (hsquare i j hij) (hsquare k l hkl)
    simpa only [mul_assoc] using hprod

end Erdos213Hyperbola

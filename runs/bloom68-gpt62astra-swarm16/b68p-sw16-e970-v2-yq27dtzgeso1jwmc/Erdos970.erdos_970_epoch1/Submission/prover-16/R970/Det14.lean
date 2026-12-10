import Submission.R970.Line14

/-!
# Determinant and exceptional-prime bounds for common template matches

A common match at `r` makes the signed determinant divisible by `r`; no
invertibility is needed. For a noncollinear triple in the box the determinant
is nonzero and has absolute value at most `8 Z²`. The product of distinct
prime divisors then bounds the number of common matches. The same bin bound
handles the exceptional primes dividing the difference of two abscissas.
-/

namespace Erdos970.Det14

open Erdos970.Line14

/-- The signed determinant of `q - p` and `u - p`, in `(P,t)` coordinates. -/
def det (p q u : Point) : ℤ :=
  (q.1 - p.1) * (u.2 - p.2) - (q.2 - p.2) * (u.1 - p.1)

theorem det_eq_zero_iff_on {p q u : Point} (hxy : p.1 ≠ q.1) :
    det p q u = 0 ↔ (Line.through p q).On u :=
  sub_eq_zero.trans (Line.through_on_iff_det hxy).symm

/-- Three congruences to the same value force divisibility, even at a
composite modulus or when some abscissas coincide modulo `r`. -/
theorem dvd_det {p q u : Point} {r w theta : ℤ}
    (hp : w ≡ p.2 + p.1 * theta [ZMOD r]) (hq : w ≡ q.2 + q.1 * theta [ZMOD r])
    (hu : w ≡ u.2 + u.1 * theta [ZMOD r]) : r ∣ det p q u := by
  let f (x : Point) := x.2 + x.1 * theta
  have hpq : r ∣ f q - f p := (hp.symm.trans hq).dvd
  have hpu : r ∣ f u - f p := (hp.symm.trans hu).dvd
  calc
    r ∣ (q.1 - p.1) * (f u - f p) - (u.1 - p.1) * (f q - f p) :=
      dvd_sub (dvd_mul_of_dvd_right hpu _) (dvd_mul_of_dvd_right hpq _)
    _ = det p q u := by dsimp [f, det]; ring

private theorem abs_sub_bound {x y T : ℝ} (hx : 0 ≤ x ∧ x ≤ T) (hy : 0 ≤ y ∧ y ≤ T) :
    |x - y| ≤ T := abs_sub_le_iff.mpr
  ⟨(sub_le_self _ hy.1).trans hx.2, (sub_le_self _ hx.1).trans hy.2⟩

/-- Both coordinate differences in each minor have absolute value at most `2 Z`. -/
theorem abs_det_le {Z : ℝ} {p q u : Point} (hp : InBox Z p) (hq : InBox Z q)
    (hu : InBox Z u) : |(det p q u : ℝ)| ≤ 8 * Z ^ 2 := by
  have hZ : 0 ≤ 2 * Z := hp.bounds.1.1.trans hp.bounds.1.2
  calc
    |(det p q u : ℝ)| ≤ |(q.1 : ℝ) - p.1| * |(u.2 : ℝ) - p.2| +
        |(q.2 : ℝ) - p.2| * |(u.1 : ℝ) - p.1| := by
      unfold det
      push_cast
      simpa only [abs_mul] using abs_sub (((q.1 : ℝ) - p.1) * ((u.2 : ℝ) - p.2))
        (((q.2 : ℝ) - p.2) * ((u.1 : ℝ) - p.1))
    _ ≤ (2 * Z) * (2 * Z) + (2 * Z) * (2 * Z) := add_le_add
      (mul_le_mul (abs_sub_bound hq.bounds.1 hp.bounds.1) (abs_sub_bound hu.bounds.2 hp.bounds.2)
        (abs_nonneg _) hZ)
      (mul_le_mul (abs_sub_bound hq.bounds.2 hp.bounds.2) (abs_sub_bound hu.bounds.1 hp.bounds.1)
        (abs_nonneg _) hZ)
    _ = _ := by ring

/-- The full prime bin, with no sign restriction on `D` and no nonemptiness
restriction on `R`. Its product divides `D.natAbs` and is at least `2 ^ card`. -/
theorem prime_bin_bound (D : ℤ) (R : Finset ℕ) (hP : ∀ r ∈ R, r.Prime) (hD : D ≠ 0) :
    ((R.filter fun r : ℕ => (r : ℤ) ∣ D).card : ℝ) ≤ Real.log |(D : ℝ)| / Real.log 2 := by
  let S := R.filter fun r : ℕ => (r : ℤ) ∣ D
  have hN := Int.natAbs_pos.mpr hD
  have hsub : S ⊆ D.natAbs.primeFactors := by
    intro r hr
    obtain ⟨hR, hd⟩ := Finset.mem_filter.mp hr
    have hd' : r ∣ D.natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
    exact (hP r hR).mem_primeFactors hd' hN.ne'
  have hdvd : (∏ r ∈ S, r) ∣ D.natAbs :=
    (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  have hpow : 2 ^ S.card ≤ D.natAbs :=
    (Finset.pow_card_le_prod S id 2 (fun _ hr => (Nat.prime_of_mem_primeFactors (hsub hr)).two_le)).trans
      (Nat.le_of_dvd hN hdvd)
  have hpow' : (2 : ℝ) ^ S.card ≤ (D.natAbs : ℝ) := by exact_mod_cast hpow
  rw [Nat.cast_natAbs, Int.cast_abs] at hpow'
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow'

/-- Monotone real-envelope version, convenient for a box estimate. -/
theorem prime_bin_bound_of_le (D : ℤ) (R : Finset ℕ) {B : ℝ}
    (hP : ∀ r ∈ R, r.Prime) (hD : D ≠ 0) (hB : |(D : ℝ)| ≤ B) :
    ((R.filter fun r : ℕ => (r : ℤ) ∣ D).card : ℝ) ≤ Real.log B / Real.log 2 :=
  (prime_bin_bound D R hP hD).trans <| div_le_div_of_nonneg_right
    (Real.log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hD)) hB)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- Natural-envelope form for a bound on `D.natAbs`. -/
theorem prime_bin_bound_of_natAbs_le (D : ℤ) (R : Finset ℕ) {B : ℕ}
    (hP : ∀ r ∈ R, r.Prime) (hD : D ≠ 0) (hB : D.natAbs ≤ B) :
    ((R.filter fun r : ℕ => (r : ℤ) ∣ D).card : ℝ) ≤ Real.log (B : ℝ) / Real.log 2 := by
  apply prime_bin_bound_of_le D R hP hD
  simpa only [Nat.cast_natAbs, Int.cast_abs] using (Nat.cast_le.mpr hB : (D.natAbs : ℝ) ≤ B)

/-- Tests at which the point matches the template. -/
def Matches (R : Finset ℕ) (w theta : ℕ → ℤ) (x : Point) : Finset ℕ :=
  R.filter fun r => w r ≡ x.2 + x.1 * theta r [ZMOD (r : ℤ)]

@[simp] theorem mem_Matches {R : Finset ℕ} {w theta : ℕ → ℤ} {x : Point} {r : ℕ} :
    r ∈ Matches R w theta x ↔ r ∈ R ∧ w r ≡ x.2 + x.1 * theta r [ZMOD (r : ℤ)] :=
  Finset.mem_filter

/-- The common-match cap for a triple whose third point is off the line.
The instance parameter allows the same result for classical intersections
(e.g. `Triple14.common`) as well as the computable ones on `ℕ`. -/
theorem shared3_le (R : Finset ℕ) (w theta : ℕ → ℤ) {Z : ℝ} {x y z : Point}
    [dec : DecidableEq ℕ] (hP : ∀ r ∈ R, r.Prime) (hx : InBox Z x) (hy : InBox Z y) (hz : InBox Z z)
    (hxy : x.1 ≠ y.1) (hoff : ¬ (Line.through x y).On z) :
    ((Matches R w theta x ∩ Matches R w theta y ∩ Matches R w theta z).card : ℝ) ≤
      Real.log (8 * Z ^ 2) / Real.log 2 := by
  have hsub : Matches R w theta x ∩ Matches R w theta y ∩ Matches R w theta z ⊆
      R.filter fun r : ℕ => (r : ℤ) ∣ det x y z := by
    intro r hr
    obtain ⟨hrxy, hrz⟩ := Finset.mem_inter.mp hr
    obtain ⟨hrx, hry⟩ := Finset.mem_inter.mp hrxy
    exact Finset.mem_filter.mpr ⟨(mem_Matches.mp hrx).1,
      dvd_det (mem_Matches.mp hrx).2 (mem_Matches.mp hry).2 (mem_Matches.mp hrz).2⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans <|
    prime_bin_bound_of_le (det x y z) R hP (fun h => hoff ((det_eq_zero_iff_on hxy).mp h))
      (abs_det_le hx hy hz)

/-- Exceptional primes for the pair in `Line.template_fit`, with the same
orientation `x.1 - y.1` and the same logarithmic cap as for a bad triple. -/
theorem divdiff_le (R : Finset ℕ) {Z : ℝ} {x y : Point} (hP : ∀ r ∈ R, r.Prime)
    (hZ : 1 ≤ Z) (hx : InBox Z x) (hy : InBox Z y) (hxy : x.1 ≠ y.1) :
    ((R.filter fun r : ℕ => (r : ℤ) ∣ x.1 - y.1).card : ℝ) ≤ Real.log (8 * Z ^ 2) / Real.log 2 := by
  apply prime_bin_bound_of_le (x.1 - y.1) R hP (sub_ne_zero.mpr hxy)
  rw [Int.cast_sub]
  exact (abs_sub_bound hx.bounds.1 hy.bounds.1).trans (by nlinarith [sq_nonneg (Z - 1)])

end Erdos970.Det14

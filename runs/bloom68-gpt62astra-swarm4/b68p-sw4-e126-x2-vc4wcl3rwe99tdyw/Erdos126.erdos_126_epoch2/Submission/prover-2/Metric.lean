import FormalConjecturesUtil

/-!
# Projective distance on positive integers

The distance from `a` to `b` is the logarithm of the product of the numerator and the
denominator of the reduced fraction `a/b`. On a set with smooth pairwise sums, the distance
is bounded by the total excess prime valuations of `a+b` relative to those of `2*a`.
-/

namespace Erdos126

noncomputable def distLog (a b : ℕ) : ℝ :=
  Real.log a + Real.log b - 2 * Real.log (a.gcd b)

@[simp] theorem distLog_self (a : ℕ) : distLog a a = 0 := by
  simp [distLog]; ring

theorem distLog_comm (a b : ℕ) : distLog a b = distLog b a := by
  rw [distLog, distLog, Nat.gcd_comm a b, add_comm]

private lemma log_nat_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Real.log ((a*b : ℕ) : ℝ) = Real.log a + Real.log b := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

private lemma log_nat_le {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : Real.log a ≤ Real.log b :=
  Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

/-- The triangle inequality follows from `gcd(a,b) * gcd(b,c) ∣ b * gcd(a,c)`. -/
theorem distLog_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c) :
    distLog a c ≤ distLog a b + distLog b c := by
  have hd : a.gcd b * b.gcd c ∣ b * a.gcd c := by
    rw [← Nat.gcd_mul_left b a c]
    apply Nat.dvd_gcd
    · rw [mul_comm b a]
      exact mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)
    · exact mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..)
  have hab := Nat.gcd_pos_of_pos_left b ha
  have hbc := Nat.gcd_pos_of_pos_left c hb
  have hac := Nat.gcd_pos_of_pos_left c ha
  have h := log_nat_le (Nat.mul_pos hab hbc) (Nat.le_of_dvd (Nat.mul_pos hb hac) hd)
  rw [log_nat_mul hab hbc, log_nat_mul hb hac] at h
  unfold distLog
  linarith

/-- Rewrite the logarithm of a natural number as the sum of the valuation log weights
on a finite set containing all its prime divisors. -/
theorem log_nat_sum_over {S : Finset ℕ} {n : ℕ} (hS : n.primeFactors ⊆ S) :
    Real.log n = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · simpa only [Nat.support_factorization] using hS
  · simp

/-- For a pair with `S`-smooth sum, the excess valuations provide a bound on their
projective distance. -/
theorem distLog_le_four_sum {S : Finset ℕ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) (hS : (a+b).primeFactors ⊆ S) :
    distLog a b ≤ 4 * ∑ p ∈ S,
      (((a+b).factorization p - (2*a).factorization p : ℕ) : ℝ) * Real.log p := by
  let g := a.gcd b
  let d := (a+b).gcd (2*a)
  let z := (a+b)/d
  have hab : 0 < a+b := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hga : g ∣ a := Nat.gcd_dvd_left ..
  have hgb : g ∣ b := Nat.gcd_dvd_right ..
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hab
  have hds : d ∣ a+b := Nat.gcd_dvd_left ..
  have hda : d ∣ 2*a := Nat.gcd_dvd_right ..
  have hdle : d ≤ 2*g := by
    apply Nat.le_of_dvd (Nat.mul_pos (by decide) hg)
    change d ∣ 2 * a.gcd b
    rw [← Nat.gcd_mul_left]
    refine Nat.dvd_gcd hda ?_
    apply (Nat.dvd_add_iff_right hda).2
    rw [← Nat.mul_add]
    exact dvd_mul_of_dvd_right hds _
  have hz : 0 < z := Nat.div_pos (Nat.le_of_dvd hab hds) hd
  have hzd : z*d = a+b := Nat.div_mul_cancel hds
  have hz2 : 2 ≤ z := by
    by_contra! hzlt
    have he : z = 1 := by omega
    rw [he, one_mul] at hzd
    have hleA := Nat.le_of_dvd ha hga
    have hleB := Nat.le_of_dvd hb hgb
    omega
  have hzdlog := log_nat_mul hz hd
  rw [hzd] at hzdlog
  have hdlg := log_nat_le hd hdle
  rw [log_nat_mul (by decide) hg] at hdlg
  have hlogz := log_nat_le (by decide : 0 < 2) hz2
  have hloga := log_nat_le ha (by omega : a ≤ a+b)
  have hlogb := log_nat_le hb (by omega : b ≤ a+b)
  have hbound : distLog a b ≤ 4 * Real.log z := by
    change Real.log a + Real.log b - 2 * Real.log g ≤ _
    linarith
  have hSz : z.primeFactors ⊆ S :=
    (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hds) hab.ne').trans hS
  have hfac (p : ℕ) : z.factorization p =
      (a+b).factorization p - (2*a).factorization p := by
    change ((a+b)/d).factorization p = _
    rw [Nat.factorization_div hds, Finsupp.tsub_apply]
    dsimp [d]
    rw [Nat.factorization_gcd hab.ne' (by positivity), Finsupp.inf_apply]
    omega
  rwa [log_nat_sum_over hSz, show (∑ p ∈ S, (z.factorization p : ℝ) * Real.log p) = _ from
    Finset.sum_congr rfl fun p _ => by rw [hfac]] at hbound

end Erdos126

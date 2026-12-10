import Submission.Basic
/-! The common part of reduced pair sums and differences. -/
namespace Erdos126
private theorem gcd_add_dist_dvd_two_mul_gcd (a b : ℕ) :
    Nat.gcd (a+b) (a.dist b) ∣ 2 * a.gcd b := by
  rw [← Nat.gcd_mul_left 2]
  let g := Nat.gcd (a+b) (a.dist b)
  have hs : g ∣ a+b := Nat.gcd_dvd_left _ _
  have hd : g ∣ a.dist b := Nat.gcd_dvd_right _ _
  change g ∣ (2*a).gcd (2*b)
  apply Nat.dvd_gcd
  · rcases le_total a b with h | h
    · rw [Nat.dist_eq_sub_of_le h] at hd
      convert Nat.dvd_sub hs hd using 1; omega
    · rw [Nat.dist_eq_sub_of_le_right h] at hd
      convert Nat.dvd_add hs hd using 1; omega
  · rcases le_total a b with h | h
    · rw [Nat.dist_eq_sub_of_le h] at hd
      convert Nat.dvd_add hs hd using 1; omega
    · rw [Nat.dist_eq_sub_of_le_right h] at hd
      convert Nat.dvd_sub hs hd using 1; omega
theorem gcd_nsum_ndiff_dvd_two {a b : ℕ} (ha : 0<a) :
    Nat.gcd (nsum a b) (ndiff a b) ∣ 2 := by
  have h₁ := Nat.gcd_dvd_left a b
  have h₂ := Nat.gcd_dvd_right a b
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hD : ndiff a b = (a/a.gcd b).dist (b/a.gcd b) := by
    apply Nat.div_eq_of_eq_mul_left hg
    simpa only [Nat.div_mul_cancel h₁, Nat.div_mul_cancel h₂] using
      Nat.dist_mul_right (a/a.gcd b) (a.gcd b) (b/a.gcd b)
  simpa only [nsum, hD, Nat.add_div_of_dvd_right h₁,
    Nat.gcd_div_gcd_div_gcd_of_pos_left ha, Nat.mul_one] using
    gcd_add_dist_dvd_two_mul_gcd (a/a.gcd b) (b/a.gcd b)
theorem min_fact_nsum_ndiff_le (p : ℕ) {a b : ℕ} (ha : 0 < a) :
    min ((nsum a b).factorization p) ((ndiff a b).factorization p) ≤
      (if p = 2 then 1 else 0) := by
  by_cases hs : nsum a b = 0
  · simp [hs]
  by_cases hd : ndiff a b = 0
  · simp [hd]
  have hg : (nsum a b).gcd (ndiff a b) ≠ 0 := Nat.gcd_ne_zero_left hs
  have h := (Nat.factorization_le_iff_dvd hg (by decide : 2 ≠ 0)).mpr (gcd_nsum_ndiff_dvd_two ha)
  have h' := h p
  simpa only [Nat.factorization_gcd hs hd, Nat.prime_two.factorization,
    Finsupp.inf_apply, Finsupp.single_apply, eq_comm (a := 2)] using h'
theorem fact_nsum_le_of_depth_diff (p : ℕ) {a b : ℕ} (ha : 0 < a)
    (h : (if p = 2 then 1 else 0) < (ndiff a b).factorization p) :
    (nsum a b).factorization p ≤ (if p = 2 then 1 else 0) := by
  have hd := min_fact_nsum_ndiff_le p (b:=b) ha
  omega
theorem kern_ge_of_diff_depth {p a b t : ℕ} (hp : p.Prime) (ha : 0<a) (ht : 0 < t)
    (htv : t + (if p = 2 then 1 else 0) ≤ (ndiff a b).factorization p) :
    (t : ℝ) * Real.log p ≤ kern p a b := by
  have hs := fact_nsum_le_of_depth_diff p (b:=b) ha (by omega)
  have h : t + (nsum a b).factorization p ≤ (ndiff a b).factorization p := by omega
  have h' : (t : ℝ) + ((nsum a b).factorization p : ℝ) ≤ ((ndiff a b).factorization p : ℝ) := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr h') (Real.log_nonneg (by exact_mod_cast hp.one_le))
end Erdos126

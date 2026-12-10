import Submission.Local

/-!
# Global height for the reduced sum

For positive integers `a,b`, the coprime representatives of `a/b` have
sum `rsum a b`. The logarithm of this sum obeys the height triangle
inequality and splits into the excess local valuations at the relevant primes.
-/

namespace E126
open scoped BigOperators

/-- The logarithm of the sum after dividing both entries by their gcd. -/
noncomputable def ht (a b : ℕ) : ℝ := Real.log (rsum a b)

lemma rsum_mul_gcd (a b : ℕ) : rsum a b * a.gcd b = a + b :=
  Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))

lemma rsum_pos {a b : ℕ} (ha : 0 < a) : 0 < rsum a b := by
  apply Nat.div_pos _ (Nat.gcd_pos_of_pos_left b ha)
  exact (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)).trans (Nat.le_add_right a b)

lemma three_le_rsum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) : 3 ≤ rsum a b := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hgb : g ∣ b := Nat.gcd_dvd_right _ _
  have hu : 0 < a / g := Nat.div_pos (Nat.le_of_dvd ha hga) hg
  have hv : 0 < b / g := Nat.div_pos (Nat.le_of_dvd hb hgb) hg
  have hne : a / g ≠ b / g := by
    intro he
    apply hab
    rw [← Nat.div_mul_cancel hga, he, Nat.div_mul_cancel hgb]
  change 3 ≤ (a+b) / g
  rw [Nat.add_div_of_dvd_left hgb]
  omega

lemma ht_comm (a b : ℕ) : ht a b = ht b a := by
  simp [ht, rsum, Nat.add_comm a b, Nat.gcd_comm a b]

lemma ht_tri {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ht a b ≤ ht a c + ht b c := by
  have hg' : (a.gcd c).gcd (b.gcd c) ∣ a.gcd b :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have hl' : (a.gcd c).lcm (b.gcd c) ∣ c := Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hm : a.gcd c * b.gcd c ≤ a.gcd b * c := by
    rw [← Nat.gcd_mul_lcm]
    exact Nat.mul_le_mul (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha) hg') (Nat.le_of_dvd hc hl')
  have hnat : rsum a b ≤ rsum a c * rsum b c := by
    have g1 := Nat.gcd_pos_of_pos_left c ha
    have g2 := Nat.gcd_pos_of_pos_left c hb
    have g3 := Nat.gcd_pos_of_pos_left b ha
    apply Nat.le_of_mul_le_mul_right (c := a.gcd b * (a.gcd c * b.gcd c)) _ (by positivity)
    calc
      rsum a b * (a.gcd b * (a.gcd c * b.gcd c))
          = (a+b) * (a.gcd c * b.gcd c) := by rw [← mul_assoc, rsum_mul_gcd]
      _ ≤ (a+b) * (a.gcd b * c) := Nat.mul_le_mul_left _ hm
      _ = ((a+b)*c) * a.gcd b := by ring
      _ ≤ ((a+c)*(b+c))*a.gcd b := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (rsum a c * rsum b c) * (a.gcd b * (a.gcd c * b.gcd c)) := by
        rw [← rsum_mul_gcd a c, ← rsum_mul_gcd b c]
        ring
  have hac : 0 < (rsum a c : ℝ) := by exact_mod_cast rsum_pos (b := c) ha
  have hbc : 0 < (rsum b c : ℝ) := by exact_mod_cast rsum_pos (b := c) hb
  unfold ht
  rw [← Real.log_mul hac.ne' hbc.ne']
  exact Real.log_le_log (by exact_mod_cast rsum_pos (b := b) ha) (by exact_mod_cast hnat)

lemma rdif_pos {a b : ℕ} (ha : 0 < a) (_hb : 0 < b) (hab : a ≠ b) : 0 < rdif a b := by
  have h : 0 < a-b + (b-a) := by omega
  have hw := Nat.gcd_dvd_left a b
  have hz := Nat.gcd_dvd_right a b
  apply Nat.div_pos _ (Nat.gcd_pos_of_pos_left b ha)
  exact Nat.le_of_dvd h (Nat.dvd_add (Nat.dvd_sub hw hz) (Nat.dvd_sub hz hw))

lemma log_rdif_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Real.log (rdif a b) ≤ ht a b := by
  have hle : rdif a b ≤ rsum a b := Nat.div_le_div_right (by omega)
  exact Real.log_le_log (by exact_mod_cast rdif_pos ha hb hab) (by exact_mod_cast hle)

lemma log_fact_sum (S : Finset ℕ) {x : ℕ} (hx : 0 < x) (hs : x.primeFactors ⊆ S) :
    ∑ p ∈ S, (x.factorization p : ℝ) * Real.log p = Real.log x := by
  classical
  have hz {p : ℕ} (hp : p ∉ x.primeFactors) : x.factorization p = 0 := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
  have hprod : ∏ p ∈ x.primeFactors, p ^ (x.factorization p) = x := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hx.ne'
  have hrprod : ∏ p ∈ x.primeFactors, (p : ℝ) ^ x.factorization p = x := by exact_mod_cast hprod
  calc
    ∑ p ∈ S, (x.factorization p : ℝ) * Real.log p
        = ∑ p ∈ x.primeFactors, (x.factorization p : ℝ) * Real.log p :=
          (Finset.sum_subset hs fun p _ h => by simp [hz h]).symm
    _ = Real.log (∏ p ∈ x.primeFactors, (p : ℝ)^x.factorization p) := by
      rw [Real.log_prod fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
      simp [Real.log_pow]
    _ = _ := congrArg Real.log hrprod

lemma log_fact_le (S : Finset ℕ) {x : ℕ} (hx : 0 < x) :
    ∑ p ∈ S, (x.factorization p : ℝ) * Real.log p ≤ Real.log x := by
  calc
    _ ≤ ∑ p ∈ S ∪ x.primeFactors, (x.factorization p : ℝ) * Real.log p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ =>
        mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
    _ = _ := log_fact_sum _ hx Finset.subset_union_right

/-- The level lost at the prime two is controlled by a fixed fraction of the total height. -/
lemma log_two_le_frac_ht {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    4*Real.log 2 ≤ 3*ht a b := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2^4) (show (2 : ℝ)^4 ≤ 3^3 by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  have h2 : Real.log 3 ≤ ht a b := Real.log_le_log (by norm_num) (by exact_mod_cast three_le_rsum ha hb hab)
  norm_num only [Nat.cast_ofNat] at h
  linarith

end E126

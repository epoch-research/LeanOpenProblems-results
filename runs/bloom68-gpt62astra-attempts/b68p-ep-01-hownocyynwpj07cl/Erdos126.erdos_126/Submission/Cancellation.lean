import Submission.Common

/-! A large separation gives a large prime weight. Two large weights at the same
prime force a valuation defect between the corresponding points. -/

namespace Erdos126

/-- For reduced positive summands, their sum is at least their maximum plus one.
Thus its square is at least four times that maximum. -/
private lemma sep_le_reduced_log {x z : ℕ} (hx : 0 < x) (hz : 0 < z) :
    sep x z ≤ 2 * (Real.log (((x + z) / x.gcd z : ℕ) : ℝ) - Real.log 2) := by
  let g := x.gcd z
  let m := max x z / g
  let u := (x + z) / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left z hx
  have hgx : g ∣ x := Nat.gcd_dvd_left x z
  have hgz : g ∣ z := Nat.gcd_dvd_right x z
  have hx' := Nat.div_pos (Nat.le_of_dvd hx hgx) hg
  have hz' := Nat.div_pos (Nat.le_of_dvd hz hgz) hg
  have hu : u = x / g + z / g := Nat.add_div_of_dvd_right hgx
  have hm : 0 < m ∧ m + 1 ≤ u := by
    rcases le_total x z with h | h
    · simp only [m, max_eq_right h, hu]; omega
    · simp only [m, max_eq_left h, hu]; omega
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm.1
  have hs : (2 : ℝ) ^ 2 * m ≤ (u : ℝ) ^ 2 := calc
    _ ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith only [sq_nonneg ((m : ℝ) - 1)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm.2) 2
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ 2 * m) hs
  simp only [Real.log_mul (by norm_num : (2 : ℝ) ^ 2 ≠ 0) hm'.ne', Real.log_pow,
    Nat.cast_ofNat] at hlog
  change Real.log (m : ℝ) ≤ 2 * (Real.log (u : ℝ) - Real.log 2)
  linarith only [hlog]

/-- The only prime that can contribute a discount is `2`. -/
private lemma discount_le (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∑ p ∈ S, ((2 : ℕ).factorization p : ℝ) * Real.log p ≤ Real.log 2 := by
  calc
    _ = ∑ p ∈ S, if p = 2 then Real.log 2 else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      split_ifs with heq
      · subst p; simp [Nat.prime_two.factorization]
      · have := (hS p hp).two_le
        simp [Nat.factorization_eq_zero_of_lt (by omega : 2 < p)]
    _ ≤ _ := by
      rw [Finset.sum_ite_eq']
      split <;> first | exact le_rfl | exact Real.log_nonneg (by norm_num)

/-- Some allowed prime accounts for a share of the separation. -/
theorem exists_weight (S : Finset ℕ) {x z : ℕ} (hx : 0 < x) (hz : 0 < z)
    (hSne : S.Nonempty) (hS : ∀ p ∈ S, Nat.Prime p) (hs : (x+z).primeFactors ⊆ S) :
    ∃ p ∈ S, sep x z ≤ 2 * (S.card : ℝ) * weight p x z := by
  let u := (x + z) / x.gcd z
  have hd : x.gcd z ∣ x + z := Nat.dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have hus : u.primeFactors ⊆ S :=
    (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) (by omega)).trans hs
  have hlog : Real.log (u : ℝ) = ∑ p ∈ S, (u.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization u]
    exact u.factorization.sum_of_support_subset hus _ (by simp)
  have hmass : Real.log (u : ℝ) - Real.log 2 ≤ ∑ p ∈ S, weight p x z := by
    simp only [weight, sub_mul, Finset.sum_sub_distrib]
    exact sub_le_sub hlog.le (discount_le S hS)
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image S (fun q => weight q x z) hSne
  refine ⟨p, hp, ?_⟩
  calc
    sep x z ≤ 2 * (Real.log (u : ℝ) - Real.log 2) := sep_le_reduced_log hx hz
    _ ≤ 2 * ∑ q ∈ S, weight q x z := mul_le_mul_of_nonneg_left hmass (by norm_num)
    _ ≤ 2 * ∑ _q ∈ S, weight p x z :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hmax) (by norm_num)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- The gcd removed from `x + y` is also `gcd x (x + y)`. A positive
exponent in the quotient therefore starts strictly above the exponent in `x`. -/
private lemma lift_reduced_power {p x y k : ℕ} (hp : Nat.Prime p) (hx : 0 < x)
    (hk : 0 < k) (hle : k ≤ ((x + y) / x.gcd y).factorization p) :
    p ^ (x.factorization p + k) ∣ x + y := by
  have hd : x.gcd y ∣ x + y := Nat.dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have hn : x + y ≠ 0 := by omega
  rw [Nat.factorization_div hd, Finsupp.tsub_apply, ← Nat.gcd_self_add_right x y,
    Nat.factorization_gcd hx.ne' hn, Finsupp.inf_apply] at hle
  apply (hp.pow_dvd_iff_le_factorization hn).mpr
  omega

/-- If a power exceeding the valuation of `a` divides `a + b`, the valuation
of `b` cannot exceed that of `a`: the next power would divide `a` as well. -/
private lemma val_le_of_high_power {p k a b : ℕ} (hp : Nat.Prime p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hk : a.factorization p < k) (h : p ^ k ∣ a + b) : b.factorization p ≤ a.factorization p := by
  by_contra! hgt
  have hb' := (hp.pow_dvd_iff_le_factorization hb).mpr (Nat.succ_le_of_lt hgt)
  have hab' := (pow_dvd_pow p (Nat.succ_le_of_lt hk)).trans h
  exact Nat.pow_succ_factorization_not_dvd ha hp ((Nat.dvd_add_iff_left hb').mpr hab')

/-- Two large weights force a common prime power into the difference, while
the valuation of the sum is bounded by that of `2*x`. -/
theorem cluster_defect {p x b c : ℕ} {t : ℝ} (hp : Nat.Prime p) (hx : 0 < x)
    (hb : 0 < b) (hc : 0 < c) (hne : b ≠ c) (ht : 0 < t)
    (hwb : t ≤ weight p x b) (hwc : t ≤ weight p x c) :
    t ≤ (((Nat.dist b c).factorization p : ℝ) - ((b+c).factorization p : ℝ)) * Real.log p := by
  let s := x.factorization p
  let a := (2 : ℕ).factorization p
  let e (y : ℕ) := ((x + y) / x.gcd y).factorization p
  let k := min (e b) (e c)
  have hmin : t ≤ ((k : ℝ) - a) * Real.log p := by
    rcases le_total (e b) (e c) with h | h
    · rw [show k = e b from min_eq_left h]; exact hwb
    · rw [show k = e c from min_eq_right h]; exact hwc
  have hlog := Real.log_natCast_nonneg p
  have hak : a < k := by
    exact_mod_cast sub_pos.mp (pos_of_mul_pos_left (ht.trans_le hmin) hlog)
  have hpb : p ^ (s + k) ∣ x + b := lift_reduced_power hp hx (by omega) (min_le_left ..)
  have hpc : p ^ (s + k) ∣ x + c := lift_reduced_power hp hx (by omega) (min_le_right ..)
  have hdist : s + k ≤ (Nat.dist b c).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hne).ne').mp
    rw [← Nat.dist_add_add_left x b c, Nat.dist]
    exact Nat.dvd_add (Nat.dvd_sub hpb hpc) (Nat.dvd_sub hpc hpb)
  have htotal : p ^ (s + k) ∣ 2 * x + (b + c) := by
    rw [show 2 * x + (b + c) = (x + b) + (x + c) by omega]
    exact Nat.dvd_add hpb hpc
  have hv2 : (2 * x).factorization p = s + a := by
    rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hx.ne', Finsupp.add_apply]
    exact add_comm ..
  have hsum := val_le_of_high_power hp (by omega : 2 * x ≠ 0) (by omega : b + c ≠ 0)
    (by omega : (2 * x).factorization p < s + k) htotal
  have hnat : k + (b + c).factorization p ≤ (Nat.dist b c).factorization p + a := by omega
  have hreal : (k : ℝ) + ((b + c).factorization p : ℝ) ≤
      ((Nat.dist b c).factorization p : ℝ) + a := by exact_mod_cast hnat
  exact hmin.trans (mul_le_mul_of_nonneg_right (by linarith only [hreal]) hlog)

end Erdos126

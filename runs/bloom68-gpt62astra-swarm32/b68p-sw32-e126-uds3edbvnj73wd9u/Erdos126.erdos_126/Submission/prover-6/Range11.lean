import FormalConjecturesUtil

/-! # Relative bounds for prime-power windows of pairwise sums -/
namespace Erdos126

private theorem logOrd11 {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    (n.factorization p : ℝ) * Real.log p ≤ Real.log n := by
  rw [← Real.log_pow]
  apply Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp) _)
  exact_mod_cast Nat.le_of_dvd hn (Nat.ordProj_dvd n p)

/-- The relevant valuation window at each prime is controlled just by relative heights. -/
theorem ordRange11 {p x y z : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (((x+y).factorization p - z.factorization p : ℕ):ℝ) * Real.log p ≤
    Real.log 2 + Real.log ((max x y : ℕ) / (x.gcd y : ℝ)) +
      Real.log ((max x z : ℕ) / (x.gcd z : ℝ)) := by
  have hg : 0 < x.gcd y := Nat.gcd_pos_of_pos_left _ hx
  have ht : 0 < x.gcd z := Nat.gcd_pos_of_pos_left _ hx
  have hgd : x.gcd y ∣ x+y := Nat.dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have htd : x.gcd z ∣ x := Nat.gcd_dvd_left ..
  have hval : (x+y).factorization p - z.factorization p ≤
      ((x+y)/(x.gcd y)).factorization p + (x/(x.gcd z)).factorization p := by
    have h1 := ((Nat.factorization_le_iff_dvd hg.ne' hx.ne').mpr (Nat.gcd_dvd_left x y)) p
    have h2 := ((Nat.factorization_le_iff_dvd ht.ne' hz.ne').mpr (Nat.gcd_dvd_right x z)) p
    simp only [Nat.factorization_div hgd, Nat.factorization_div htd, Finsupp.tsub_apply]
    omega
  have hu := logOrd11 (p := p) (Nat.div_pos (Nat.le_of_dvd (by omega) hgd) hg) hp.pos
  have hv := logOrd11 (p := p) (Nat.div_pos (Nat.le_of_dvd hx htd) ht) hp.pos
  have hm := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hval) (Real.log_natCast_nonneg p)
  push_cast only [Nat.cast_add, Nat.cast_div_charZero hgd, Nat.cast_div_charZero htd] at hm hu hv
  have ha : 0 < ((max x y : ℕ) / (x.gcd y : ℝ)) := by positivity
  have hu' : Real.log (((x:ℝ)+y)/(x.gcd y : ℝ)) ≤
      Real.log 2 + Real.log ((max x y : ℕ) / (x.gcd y : ℝ)) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ha.ne', ← mul_div_assoc]
    apply Real.log_le_log (by positivity)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (show x+y ≤ 2*max x y by omega)
  have hv' : Real.log ((x:ℝ)/(x.gcd z : ℝ)) ≤ Real.log ((max x z : ℕ)/(x.gcd z : ℝ)) := by
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left ..)) (Nat.cast_nonneg _)
  rw [add_mul] at hm
  linarith only [hm, hu, hv, hu', hv']

end Erdos126

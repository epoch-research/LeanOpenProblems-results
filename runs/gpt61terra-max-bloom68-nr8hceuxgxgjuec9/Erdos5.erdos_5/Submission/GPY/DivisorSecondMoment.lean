import Submission.GPY.VaughanCoefficients
import Submission.GPY.TotientHarmonic

/-!
# Elementary divisor second-moment estimates

This file develops harmonic majorants needed for the Type-II Vaughan
coefficient.  The aim is an upper bound for the mean square of a truncated
Möbius divisor sum, using only divisibility and harmonic sums.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 1500000

namespace GPY.DivisorSecondMoment

/-- The reciprocal sum over multiples of `r` up to `X` is bounded by
`H_X / r`. -/
theorem sum_reciprocal_multiples_le (X r : ℕ) :
    (∑ d ∈ (Finset.Icc 1 X).filter (fun d => r ∣ d), 1 / (d : ℝ)) ≤
      (harmonic X : ℝ) / (r : ℝ) := by
  classical
  by_cases hr : r = 0
  · subst r
    have hzero : (Finset.Icc 1 X).filter (fun d => 0 ∣ d) = ∅ := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      intro h
      have hd : d = 0 := Nat.eq_zero_of_zero_dvd h.2
      omega
    rw [hzero]
    simp
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    let S := (Finset.Icc 1 X).filter (fun d => r ∣ d)
    let g : ℕ → ℕ := fun d => d / r
    have hsub : S.image g ⊆ Finset.Icc 1 X := by
      intro t ht
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
      have hd' := Finset.mem_filter.mp hd
      have hdpos : 0 < d := (Finset.mem_Icc.mp hd'.1).1
      have hrd : r ≤ d := Nat.le_of_dvd hdpos hd'.2
      have htpos : 0 < d / r := Nat.div_pos hrd hrpos
      have htle : d / r ≤ X := (Nat.div_le_self d r).trans (Finset.mem_Icc.mp hd'.1).2
      exact Finset.mem_Icc.mpr ⟨htpos, htle⟩
    have hinj : Set.InjOn g S := by
      intro d hd e he hde
      have hd' := (Finset.mem_filter.mp hd).2
      have he' := (Finset.mem_filter.mp he).2
      have hdrep : r * (d / r) = d := Nat.mul_div_cancel' hd'
      have herep : r * (e / r) = e := Nat.mul_div_cancel' he'
      dsimp [g] at hde
      calc
        d = r * (d / r) := hdrep.symm
        _ = r * (e / r) := congrArg (fun z : ℕ => r * z) hde
        _ = e := herep
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr
    have hrewrite : (∑ d ∈ S, 1 / (d : ℝ)) =
        (1 / (r : ℝ)) * ∑ t ∈ S.image g, 1 / (t : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro d hd
      have hd' := (Finset.mem_filter.mp hd).2
      have hdrep : r * (d / r) = d := Nat.mul_div_cancel' hd'
      change 1 / (d : ℝ) = (1 / (r : ℝ)) * (1 / ((d / r : ℕ) : ℝ))
      conv_lhs => rw [← hdrep, Nat.cast_mul]
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring
    have hharm : (∑ t ∈ Finset.Icc 1 X, 1 / (t : ℝ)) = (harmonic X : ℝ) := by
      simp [harmonic_eq_sum_Icc, one_div]
    calc
      _ = (1 / (r : ℝ)) * ∑ t ∈ S.image g, 1 / (t : ℝ) := hrewrite
      _ ≤ (1 / (r : ℝ)) * ∑ t ∈ Finset.Icc 1 X, 1 / (t : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro t ht hnot
        positivity
      _ = (harmonic X : ℝ) / (r : ℝ) := by rw [hharm]; ring


/-- A common-divisor expansion majorizes a reciprocal lcm. -/
theorem inv_lcm_le_common_divisors (X d e : ℕ)
    (hd : d ∈ Finset.Icc 1 X) (he : e ∈ Finset.Icc 1 X) :
    1 / (Nat.lcm d e : ℝ) ≤
      ∑ r ∈ Finset.Icc 1 X,
        if r ∣ d ∧ r ∣ e then (r : ℝ) / ((d : ℝ) * (e : ℝ)) else 0 := by
  classical
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hepos : 0 < e := (Finset.mem_Icc.mp he).1
  have hgpos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hdpos
  have hgl : Nat.gcd d e ≤ X := (Nat.gcd_le_left e hdpos).trans (Finset.mem_Icc.mp hd).2
  have hgmem : Nat.gcd d e ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨hgpos, hgl⟩
  have hgd : Nat.gcd d e ∣ d := Nat.gcd_dvd_left d e
  have hge : Nat.gcd d e ∣ e := Nat.gcd_dvd_right d e
  have hlpos : 0 < Nat.lcm d e := Nat.lcm_pos hdpos hepos
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have her : (e : ℝ) ≠ 0 := by exact_mod_cast hepos.ne'
  have hlr : (Nat.lcm d e : ℝ) ≠ 0 := by exact_mod_cast hlpos.ne'
  have hmul : (Nat.gcd d e : ℝ) * (Nat.lcm d e : ℝ) = (d : ℝ) * (e : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm d e
  have hid : 1 / (Nat.lcm d e : ℝ) =
      (Nat.gcd d e : ℝ) / ((d : ℝ) * (e : ℝ)) := by
    apply (div_eq_div_iff hlr (mul_ne_zero hdr her)).2
    simpa [mul_comm] using hmul.symm
  rw [hid]
  have h := Finset.single_le_sum (s := Finset.Icc 1 X)
    (f := fun r => if r ∣ d ∧ r ∣ e then (r : ℝ) / ((d : ℝ) * (e : ℝ)) else 0)
    (fun r hr => by split_ifs <;> positivity) hgmem
  simpa [hgd, hge] using h

/-- The reciprocal lcm double sum is bounded by the cube of a harmonic sum. -/
theorem sum_inv_lcm_le_harmonic_cube (X : ℕ) :
    (∑ d ∈ Finset.Icc 1 X, ∑ e ∈ Finset.Icc 1 X, 1 / (Nat.lcm d e : ℝ)) ≤
      (harmonic X : ℝ) ^ 3 := by
  classical
  let S := Finset.Icc 1 X
  let H : ℝ := harmonic X
  let f : ℕ → ℕ → ℝ := fun r d => if r ∣ d then 1 / (d : ℝ) else 0
  have hf0 (r d : ℕ) : 0 ≤ f r d := by
    dsimp [f]
    split_ifs <;> positivity
  have hH : 0 ≤ H := by
    have heq : H = ∑ d ∈ S, 1 / (d : ℝ) := by
      simp [H, S, harmonic_eq_sum_Icc, one_div]
    rw [heq]
    exact Finset.sum_nonneg (fun d hd => by positivity)
  have hrec (r : ℕ) : (∑ d ∈ S, f r d) ≤ H / (r : ℝ) := by
    simpa only [S, f, ← Finset.sum_filter, H] using sum_reciprocal_multiples_le X r
  have hrewrite (r d e : ℕ) :
      (if r ∣ d ∧ r ∣ e then (r : ℝ) / ((d : ℝ) * (e : ℝ)) else 0) =
        (r : ℝ) * f r d * f r e := by
    dsimp [f]
    by_cases hd : r ∣ d <;> by_cases he : r ∣ e <;> simp [hd, he, div_eq_mul_inv] <;> ring
  have hswap : (∑ d ∈ S, ∑ e ∈ S, ∑ r ∈ S,
      (r : ℝ) * f r d * f r e) =
      ∑ r ∈ S, (r : ℝ) * (∑ d ∈ S, f r d) * (∑ e ∈ S, f r e) := by
    calc
      _ = ∑ d ∈ S, ∑ r ∈ S, ∑ e ∈ S, (r : ℝ) * f r d * f r e := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [Finset.sum_comm]
      _ = ∑ r ∈ S, ∑ d ∈ S, ∑ e ∈ S, (r : ℝ) * f r d * f r e := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        ring
  have hpoint (r : ℕ) (hr : r ∈ S) :
      (r : ℝ) * (∑ d ∈ S, f r d) * (∑ e ∈ S, f r e) ≤
        H ^ 2 * (1 / (r : ℝ)) := by
    have hrpos : 0 < r := (Finset.mem_Icc.mp hr).1
    have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
    have hf : 0 ≤ ∑ d ∈ S, f r d := Finset.sum_nonneg (fun d hd => hf0 r d)
    have hh : 0 ≤ H / (r : ℝ) := div_nonneg hH hrR.le
    have hsq := mul_le_mul (hrec r) (hrec r) hf hh
    calc
      _ = (r : ℝ) * ((∑ d ∈ S, f r d) * (∑ e ∈ S, f r e)) := by ring
      _ ≤ (r : ℝ) * ((H / (r : ℝ)) * (H / (r : ℝ))) :=
        mul_le_mul_of_nonneg_left hsq hrR.le
      _ = _ := by field_simp
  have hharm : (∑ r ∈ S, 1 / (r : ℝ)) = H := by
    simp [S, H, harmonic_eq_sum_Icc, one_div]
  calc
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, ∑ r ∈ S,
        if r ∣ d ∧ r ∣ e then (r : ℝ) / ((d : ℝ) * (e : ℝ)) else 0 := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro e he
      exact inv_lcm_le_common_divisors X d e hd he
    _ = ∑ d ∈ S, ∑ e ∈ S, ∑ r ∈ S, (r : ℝ) * f r d * f r e := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      exact Finset.sum_congr rfl (fun r hr => hrewrite r d e)
    _ = ∑ r ∈ S, (r : ℝ) * (∑ d ∈ S, f r d) * (∑ e ∈ S, f r e) := hswap
    _ ≤ ∑ r ∈ S, H ^ 2 * (1 / (r : ℝ)) := Finset.sum_le_sum hpoint
    _ = H ^ 3 := by rw [← Finset.mul_sum, hharm]; ring


/-- Counting positive multiples in an initial interval. -/
theorem card_multiples_Icc (X r : ℕ) :
    ((Finset.Icc 1 X).filter (fun n => r ∣ n)).card = X / r := by
  have heq : (Finset.Icc 1 X).filter (fun n => r ∣ n) =
      (Finset.range (X + 1)).filter (fun n => n ≠ 0 ∧ r ∣ n) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    omega
  rw [heq]
  simpa only [Nat.succ_eq_add_one] using Nat.card_multiples' X r

/-- Indicator count for the positive multiples of an arbitrary modulus. -/
theorem sum_multiples_indicator_le (X r : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, if r ∣ n then (1 : ℝ) else 0) ≤
      (X : ℝ) / (r : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  have heq : (∑ _n ∈ (Finset.Icc 1 X).filter (fun n => r ∣ n), (1 : ℝ)) =
      ((X / r : ℕ) : ℝ) := by simp [card_multiples_Icc]
  rw [heq]
  exact Nat.cast_div_le

/-- A divisor count represented by divisibility indicators over a common
box. -/
theorem divisor_card_eq_indicator (X n : ℕ) (hn : n ∈ Finset.Icc 1 X) :
    (n.divisors.card : ℝ) =
      ∑ d ∈ Finset.Icc 1 X, if d ∣ n then (1 : ℝ) else 0 := by
  classical
  have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
  have hnX : n ≤ X := (Finset.mem_Icc.mp hn).2
  have hset : n.divisors = (Finset.Icc 1 X).filter (fun d => d ∣ n) := by
    ext d
    constructor
    · intro hd
      have hdpos := Nat.pos_of_mem_divisors hd
      have hdle := Nat.divisor_le hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, hdle.trans hnX⟩,
        (Nat.mem_divisors.mp hd).1⟩
    · intro hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hnpos.ne'⟩
  rw [← Finset.sum_filter, ← hset]
  simp

/-- The square of the divisor count counts ordered pairs of divisors, or
equivalently lcm-divisibility indicators. -/
theorem divisor_card_sq_eq_lcm_indicators (X n : ℕ) (hn : n ∈ Finset.Icc 1 X) :
    (n.divisors.card : ℝ) ^ 2 =
      ∑ d ∈ Finset.Icc 1 X, ∑ e ∈ Finset.Icc 1 X,
        if Nat.lcm d e ∣ n then (1 : ℝ) else 0 := by
  classical
  rw [divisor_card_eq_indicator X n hn, pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  by_cases hdn : d ∣ n <;> by_cases hen : e ∣ n <;>
    simp [Nat.lcm_dvd_iff, hdn, hen]

/-- Elementary divisor second moment: `∑_{n≤X} τ(n)^2 ≤ X H_X^3`. -/
theorem sum_divisor_card_sq_le (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 2) ≤
      (X : ℝ) * (harmonic X : ℝ) ^ 3 := by
  classical
  let S := Finset.Icc 1 X
  have hswap : (∑ n ∈ S, ∑ d ∈ S, ∑ e ∈ S,
      if Nat.lcm d e ∣ n then (1 : ℝ) else 0) =
      ∑ d ∈ S, ∑ e ∈ S, ∑ n ∈ S,
        if Nat.lcm d e ∣ n then (1 : ℝ) else 0 := by
    calc
      _ = ∑ d ∈ S, ∑ n ∈ S, ∑ e ∈ S,
          if Nat.lcm d e ∣ n then (1 : ℝ) else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [Finset.sum_comm]
  have hfactor : (∑ d ∈ S, ∑ e ∈ S, (X : ℝ) / (Nat.lcm d e : ℝ)) =
      (X : ℝ) * ∑ d ∈ S, ∑ e ∈ S, 1 / (Nat.lcm d e : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    ring
  calc
    _ = ∑ n ∈ S, ∑ d ∈ S, ∑ e ∈ S,
        if Nat.lcm d e ∣ n then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      exact divisor_card_sq_eq_lcm_indicators X n hn
    _ = ∑ d ∈ S, ∑ e ∈ S, ∑ n ∈ S,
        if Nat.lcm d e ∣ n then (1 : ℝ) else 0 := hswap
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, (X : ℝ) / (Nat.lcm d e : ℝ) := by
      exact Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun e he =>
        sum_multiples_indicator_le X (Nat.lcm d e)))
    _ = (X : ℝ) * ∑ d ∈ S, ∑ e ∈ S, 1 / (Nat.lcm d e : ℝ) := hfactor
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_lcm_le_harmonic_cube X) (Nat.cast_nonneg X)

/-- Logarithmic form of the divisor second moment. -/
theorem sum_divisor_card_sq_le_log_cube (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 2) ≤
      (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3 := by
  have hh0 : (0 : ℝ) ≤ harmonic X := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact Finset.sum_nonneg (fun n hn => inv_nonneg.mpr (Nat.cast_nonneg n))
  have hh := pow_le_pow_left₀ hh0 (harmonic_le_one_add_log X) 3
  exact (sum_divisor_card_sq_le X).trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg X))

/-- The long Vaughan coefficient has a polylogarithmic mean square, uniformly
in its truncation parameter. -/
theorem sum_mobiusDivisorSum_sq_le (V X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, (GPY.VaughanIdentity.mobiusDivisorSum V n) ^ 2) ≤
      (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3 := by
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      have h := GPY.VaughanCoefficients.abs_mobiusDivisorSum_le_card V n
      have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa only [sq_abs] using hs
    _ ≤ _ := sum_divisor_card_sq_le_log_cube X

#print axioms card_multiples_Icc
#print axioms divisor_card_sq_eq_lcm_indicators
#print axioms sum_divisor_card_sq_le
#print axioms sum_mobiusDivisorSum_sq_le
#print axioms inv_lcm_le_common_divisors
#print axioms sum_inv_lcm_le_harmonic_cube
#print axioms sum_reciprocal_multiples_le

end GPY.DivisorSecondMoment

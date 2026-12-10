import Submission.Base

/-! Arithmetic of the difference-to-sum ratio. -/
open scoped BigOperators
namespace Erdos126Proof

@[simp] theorem ratio_diag (a : ℕ) : ratio a a = 0 := by simp [ratio]

theorem ratio_swap (a b : ℕ) : ratio b a = -ratio a b := by
  unfold ratio
  rw [add_comm (b : ℚ)]
  ring

theorem ratio_eq_zero_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ratio a b = 0 ↔ a = b := by
  have h : (a : ℚ) + b ≠ 0 := by positivity
  simp [ratio, div_eq_zero_iff, h, sub_eq_zero]

theorem abs_ratio_lt_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    |ratio a b| < 1 := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  rw [ratio, abs_div, abs_of_pos (add_pos ha' hb'), div_lt_one (add_pos ha' hb')]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem num_natAbs_lt_den {q : ℚ} (hq : |q| < 1) : q.num.natAbs < q.den := by
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  rw [← q.num_div_den, abs_div, abs_of_pos hd, div_lt_one hd] at hq
  have h : (q.num.natAbs : ℚ) < q.den := by simpa only [Nat.cast_natAbs, Int.cast_abs] using hq
  exact_mod_cast h

theorem ratio_den_two_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    2 ≤ (ratio a b).den := by
  have h := num_natAbs_lt_den (abs_ratio_lt_one ha hb)
  have hn : (ratio a b).num ≠ 0 := Rat.num_ne_zero.mpr ((ratio_eq_zero_iff ha hb).not.mpr hab)
  have := Int.natAbs_pos.mpr hn
  omega

theorem ratio_den_dvd_sum (a b : ℕ) : (ratio a b).den ∣ a + b := by
  have h := Rat.den_dvd ((a : ℤ) - b) ((a : ℤ) + b)
  apply Int.natCast_dvd_natCast.mp
  convert h using 1 <;> simp [ratio, Rat.divInt_eq_div]

theorem ratio_den_primeFactors_subset {a b : ℕ} (ha : 0 < a) :
    (ratio a b).den.primeFactors ⊆ (a + b).primeFactors :=
  Nat.primeFactors_mono (ratio_den_dvd_sum a b) (by omega)

/-- The rational addition law for difference-to-sum ratios. -/
theorem ratio_triangle_identity {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ratio a b = (ratio a c - ratio b c) / (1 - ratio a c * ratio b c) := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hc' : (0 : ℚ) < c := by exact_mod_cast hc
  have hab : (a : ℚ) + b ≠ 0 := ne_of_gt (add_pos ha' hb')
  have hac : (a : ℚ) + c ≠ 0 := ne_of_gt (add_pos ha' hc')
  have hbc : (b : ℚ) + c ≠ 0 := ne_of_gt (add_pos hb' hc')
  have hprod : |ratio a c * ratio b c| < 1 := by
    rw [abs_mul]
    nlinarith [abs_ratio_lt_one ha hc, abs_ratio_lt_one hb hc,
      abs_nonneg (ratio a c), abs_nonneg (ratio b c)]
  have hd : 1 - ratio a c * ratio b c ≠ 0 := by
    have := (abs_lt.mp hprod).2
    linarith
  apply (eq_div_iff hd).mpr
  unfold ratio
  field_simp
  ring

/-- A denominator estimate for the rational addition law. -/
theorem den_sub_div_one_sub_mul_le {x y : ℚ} (hx : |x| < 1) (hy : |y| < 1) :
    ((x - y) / (1 - x * y)).den ≤ 2 * x.den * y.den := by
  let D : ℤ := (x.den : ℤ) * y.den - x.num * y.num
  let N : ℤ := x.num * y.den - y.num * x.den
  have hx' : |x.num| < (x.den : ℤ) := by
    simpa only [Int.natCast_natAbs] using
      (show (x.num.natAbs : ℤ) < x.den by exact_mod_cast num_natAbs_lt_den hx)
  have hy' : |y.num| < (y.den : ℤ) := by
    simpa only [Int.natCast_natAbs] using
      (show (y.num.natAbs : ℤ) < y.den by exact_mod_cast num_natAbs_lt_den hy)
  have hxy : |x.num * y.num| < (x.den : ℤ) * y.den := by
    rw [abs_mul]
    calc
      _ ≤ |x.num| * (y.den : ℤ) := mul_le_mul_of_nonneg_left hy'.le (abs_nonneg _)
      _ < (x.den : ℤ) * y.den :=
        mul_lt_mul_of_pos_right hx' (lt_of_le_of_lt (abs_nonneg _) hy')
  have hD : 0 < D := by dsimp [D]; linarith [(abs_lt.mp hxy).2]
  have hDle : D ≤ 2 * (x.den : ℤ) * y.den := by
    dsimp [D]
    linarith [(abs_lt.mp hxy).1]
  have hdenx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hdeny : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD)
  have heq : (x - y) / (1 - x * y) = Rat.divInt N D := by
    rw [Rat.divInt_eq_div]
    dsimp [N, D] at *
    push_cast at *
    conv_lhs => rw [← x.num_div_den, ← y.num_div_den]
    field_simp
  have hdvd := Rat.den_dvd N D
  rw [← heq] at hdvd
  have hle := (Int.le_of_dvd hD hdvd).trans hDle
  exact_mod_cast hle

theorem ratio_den_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (ratio a b).den ≤ 2 * (ratio a c).den * (ratio b c).den := by
  rw [ratio_triangle_identity ha hb hc]
  exact den_sub_div_one_sub_mul_le (abs_ratio_lt_one ha hc) (abs_ratio_lt_one hb hc)

theorem log_ratio_den_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (ratio a b).den ≤
      2 * (Real.log (ratio a c).den + Real.log (ratio b c).den) := by
  have hac : 0 ≤ Real.log (ratio a c).den :=
    Real.log_nonneg (by exact_mod_cast (ratio a c).den_pos)
  have hbc : 0 ≤ Real.log (ratio b c).den :=
    Real.log_nonneg (by exact_mod_cast (ratio b c).den_pos)
  by_cases hab : a = b
  · subst b
    simp only [ratio_diag, Rat.den_zero, Nat.cast_one, Real.log_one]
    linarith
  have htwo : Real.log 2 ≤ Real.log (ratio a c).den + Real.log (ratio b c).den := by
    by_cases he : a = c
    · have hne : b ≠ c := by omega
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (show (2 : ℝ) ≤ (ratio b c).den by exact_mod_cast ratio_den_two_le hb hc hne)
      linarith
    · have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (show (2 : ℝ) ≤ (ratio a c).den by exact_mod_cast ratio_den_two_le ha hc he)
      linarith
  have h := Real.log_le_log
    (show (0 : ℝ) < (ratio a b).den by exact_mod_cast (ratio a b).den_pos)
    (show ((ratio a b).den : ℝ) ≤ 2 * (ratio a c).den * (ratio b c).den by
      exact_mod_cast ratio_den_triangle ha hb hc)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity)] at h
  linarith

theorem sum_padicValNat_log_eq_log (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (n : ℕ) (hn : n.primeFactors ⊆ S) :
    (∑ p ∈ S, (padicValNat p n : ℝ) * Real.log p) = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization,
    Finsupp.sum_of_support_subset _ (by simpa using hn) _ (by simp)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.factorization_def n (hS p hp)]

theorem sum_padicValNat_log_le_log (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    (∑ p ∈ S, (padicValNat p n : ℝ) * Real.log p) ≤ Real.log n := by
  have hT : ∀ p ∈ S ∪ n.primeFactors, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hS p hp
    · exact Nat.prime_of_mem_primeFactors hp
  calc
    _ ≤ ∑ p ∈ S ∪ n.primeFactors, (padicValNat p n : ℝ) * Real.log p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro p hp _
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (hT p hp).one_le))
    _ = Real.log n := sum_padicValNat_log_eq_log _ hT _ Finset.subset_union_right

theorem sum_cross_eq_log_den (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {a b : ℕ} (ha : 0 < a) (_hb : 0 < b) (hab : (a + b).primeFactors ⊆ S) :
    (∑ p ∈ S, cross p a b) = Real.log (ratio a b).den := by
  exact sum_padicValNat_log_eq_log S hS _ ((ratio_den_primeFactors_subset ha).trans hab)

theorem sum_padicValRat_log_neg (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hab : (a + b).primeFactors ⊆ S) :
    (∑ p ∈ S, (padicValRat p (ratio a b) : ℝ) * Real.log p) < 0 := by
  have hnum := num_natAbs_lt_den (abs_ratio_lt_one ha hb)
  have hn : 0 < (ratio a b).num.natAbs := Int.natAbs_pos.mpr
    (Rat.num_ne_zero.mpr ((ratio_eq_zero_iff ha hb).not.mpr hne))
  have hlog : Real.log (ratio a b).num.natAbs < Real.log (ratio a b).den :=
    Real.log_lt_log (by exact_mod_cast hn) (by exact_mod_cast hnum)
  have hle := sum_padicValNat_log_le_log S hS (ratio a b).num.natAbs
  have heq := sum_padicValNat_log_eq_log S hS (ratio a b).den
    ((ratio_den_primeFactors_subset ha).trans hab)
  simp only [padicValRat_def, padicValInt, Int.cast_sub, Int.cast_natCast, sub_mul,
    Finset.sum_sub_distrib]
  linarith

end Erdos126Proof

import Submission.Survey

/-! Interval counts for the two divisibility conditions in the type I sum. -/
namespace E821.Frame
open Finset Real

/-- Count one residue class by rounding the two shifted endpoints. -/
private lemma residue_bound {u v m : ℕ} (huv : u ≤ v) (hm : 0 < m) (r : ℕ) :
    |(#{n ∈ Ico u v | n ≡ r [MOD m]} : ℝ) - ((v : ℝ) - u) / m| ≤ 2 := by
  let q (t : ℕ) : ℚ := ((t : ℚ) - r) / m
  have hq : q u ≤ q v := by unfold q; gcongr
  have h : |(#{n ∈ Ico u v | n ≡ r [MOD m]} : ℚ) - (q v - q u)| ≤ 2 := by
    rw [← Int.cast_natCast, Nat.Ico_filter_modEq_card _ _ hm,
      max_eq_left (sub_nonneg.mpr (Int.ceil_mono hq)), Int.cast_sub, abs_le]
    constructor <;> linarith only [Int.le_ceil (q u), Int.ceil_lt_add_one (q u),
      Int.le_ceil (q v), Int.ceil_lt_add_one (q v)]
  unfold q at h
  rw [← sub_div, sub_sub_sub_cancel_right] at h
  simpa using (Rat.cast_le (K := ℝ)).mpr h

/-- The joint conditions give one class modulo `x*b` or no solutions. -/
private lemma joint_bound {x b u v : ℕ} (hx : 0 < x) (hb : 0 < b) (hu : 0 < u)
    (huv : u ≤ v) :
    |(#{n ∈ Ico u v | x ∣ n ∧ b ∣ n-1} : ℝ) - ((v : ℝ) - u) / x / b| ≤
      2 + (if x.Coprime b then 0 else (v : ℝ) / x / b) := by
  have hpos (n : ℕ) (hn : n ∈ Ico u v) : 1 ≤ n := hu.trans_le (mem_Ico.mp hn).1
  split_ifs with hc
  · let r := Nat.chineseRemainder hc 0 1
    have h : {n ∈ Ico u v | x ∣ n ∧ b ∣ n-1} = {n ∈ Ico u v | n ≡ r.1 [MOD x*b]} := by
      refine filter_congr fun n hn => ?_
      rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_iff_dvd' (hpos n hn)]
      constructor
      · exact fun h => Nat.chineseRemainder_modEq_unique hc h.1 h.2.symm
      · intro h
        obtain ⟨h₁, h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr h
        exact ⟨h₁.trans r.2.1, (h₂.trans r.2.2).symm⟩
    rw [h, add_zero, div_div, ← Nat.cast_mul]
    exact residue_bound huv (Nat.mul_pos hx hb) r.1
  · have h : {n ∈ Ico u v | x ∣ n ∧ b ∣ n-1} = ∅ := by
      refine filter_eq_empty_iff.mpr ?_
      rintro n hn ⟨dx, db⟩
      exact hc (Nat.Coprime.of_dvd dx db
        ((Nat.coprime_self_sub_right (hpos n hn)).mpr (Nat.coprime_one_right n)))
    rw [h, card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg]
    · refine le_add_of_nonneg_of_le (by norm_num) ?_
      gcongr
      exact sub_le_self _ (Nat.cast_nonneg _)
    · have : 0 ≤ (v : ℝ) - u := sub_nonneg.mpr (Nat.cast_le.mpr huv)
      positivity

/-- The error from the two counts is at most four, apart from the missing
main term when `x` and `b` are not coprime. -/
theorem floor_bound (x b u v : ℕ) (hx : 0 < x) (hb : 0 < b) (hu : 0 < u) (huv : u ≤ v) :
    |∑ n ∈ Ico u v, term x b n| ≤ 4 + (if x.Coprime b then 0 else (v : ℝ) / x / b) := by
  have h : |((v : ℝ) - u) / x / b - (#{n ∈ Ico u v | x ∣ n} : ℝ) / b| ≤ 2 := by
    rw [abs_sub_comm, ← sub_div, abs_div, Nat.abs_cast]
    refine (div_le_self (abs_nonneg _) (Nat.one_le_cast.mpr hb)).trans ?_
    simpa only [Nat.modEq_zero_iff_dvd] using residue_bound huv hx 0
  unfold term
  rw [← sum_filter, sum_sub_distrib, sum_boole, filter_filter, sum_const, nsmul_eq_mul,
    ← mul_div_assoc, mul_one]
  refine (abs_sub_le _ _ _).trans ((add_le_add (joint_bound hx hb hu huv) h).trans_eq ?_)
  ring

end E821.Frame

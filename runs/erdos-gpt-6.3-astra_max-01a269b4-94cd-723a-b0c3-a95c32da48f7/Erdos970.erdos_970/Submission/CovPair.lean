import Submission.Base
import Submission.AuxDef
import Submission.Col

/-!
# Covariance for a single pair of moduli

A point `j` counted at modulus `m` and a point `k` counted at modulus `n`
can occur together for exactly one shift per common period if they agree
modulo `gcd m n`, and for no shifts otherwise. After centering, we are left
with a sum of discrepancies at that smaller modulus.
-/

set_option autoImplicit false
noncomputable section
namespace E970.CovAux
open Finset

private def hit (d a j : ℕ) : ℝ := if a ≡ j [MOD d] then 1 else 0

private lemma count_eq (x : ℝ) (a d : ℕ) :
    countMod x a d = ∑ j ∈ seg x, hit d a j := by
  simp only [countMod, hit, Nat.modEq_iff_dvd, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- A fixed point is hit once per period, also when summing over several periods. -/
private lemma sum_hit {d L : ℕ} (hd : 0 < d) (hL : d ∣ L) (j : ℕ) :
    ∑ a ∈ range L, hit d a j = (L:ℝ) / d := by
  have hone : ∑ a ∈ range d, hit d a j = 1 := by
    have hj := Nat.mod_lt j hd
    rw [sum_eq_single_of_mem (j % d) (mem_range.mpr hj)]
    · exact if_pos (Nat.mod_modEq j d)
    · intro a ha hne
      refine if_neg fun h ↦ hne ?_
      exact (h.trans (Nat.mod_modEq j d).symm).eq_of_lt_of_lt (mem_range.mp ha) hj
  obtain ⟨q, rfl⟩ := hL
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity : (d:ℝ) ≠ 0)]
  induction q with
  | zero => simp
  | succ q ih =>
    have hshift (a : ℕ) : hit d (d*q + a) j = hit d a j := by simp [hit]
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ]
    simp_rw [hshift, hone]

private lemma sum_dev_zero (x : ℝ) {d L : ℕ} (hd : 0 < d) (hL : d ∣ L) :
    ∑ a ∈ range L, dev x a d = 0 := by
  simp_rw [dev, count_eq, sum_sub_distrib]
  rw [sum_comm]
  simp_rw [sum_hit hd hL]
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_range, ColAux.card_seg]
  ring

/-- The generalized CRT and uniqueness in the range of the lcm. -/
private lemma sum_hit_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j k : ℕ) :
    ∑ a ∈ range (Nat.lcm m n), hit m a j * hit n a k = hit (Nat.gcd m n) j k := by
  by_cases h : j ≡ k [MOD Nat.gcd m n]
  · let r := Nat.chineseRemainder' h
    have hr : r.val < Nat.lcm m n := Nat.chineseRemainder'_lt_lcm h hm.ne' hn.ne'
    rw [sum_eq_single_of_mem r.val (mem_range.mpr hr)]
    · simp only [hit, if_pos r.property.1, if_pos r.property.2, if_pos h, mul_one]
    · intro a ha hne
      by_cases hj : a ≡ j [MOD m]
      · have hk : ¬ a ≡ k [MOD n] := fun hk ↦ hne <|
          (Nat.mod_lcm (hj.trans r.property.1.symm) (hk.trans r.property.2.symm)).eq_of_lt_of_lt
            (mem_range.mp ha) hr
        simp [hit, hk]
      · simp [hit, hj]
  · rw [show hit (Nat.gcd m n) j k = 0 from if_neg h]
    refine sum_eq_zero fun a _ ↦ ?_
    by_cases hj : a ≡ j [MOD m]
    · have hk : ¬ a ≡ k [MOD n] := fun hk ↦ h <|
        (hj.symm.of_dvd (Nat.gcd_dvd_left m n)).trans (hk.of_dvd (Nat.gcd_dvd_right m n))
      simp [hit, hk]
    · simp [hit, hj]

private lemma gcd_lcm (m n : ℕ) :
    (Nat.gcd m n:ℝ) * Nat.lcm m n = (m:ℝ) * n := by
  exact_mod_cast Nat.gcd_mul_lcm m n

private lemma sum_hit_dev (x : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℕ) :
    ∑ a ∈ range (Nat.lcm m n), hit m a j * dev x a n = dev x j (Nat.gcd m n) := by
  have hl : (Nat.lcm m n:ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hm hn).ne'
  have hmean (t : ℝ) : (Nat.lcm m n:ℝ) / m * (t / n) = t / Nat.gcd m n := by
    rw [div_mul_div_comm, ← gcd_lcm, mul_comm (Nat.lcm m n:ℝ), mul_div_mul_right _ _ hl]
  simp_rw [dev, mul_sub, sum_sub_distrib]
  rw [← sum_mul, sum_hit hm (Nat.dvd_lcm_left m n), hmean]
  simp_rw [count_eq, mul_sum]
  rw [sum_comm]
  simp_rw [sum_hit_mul hm hn]

/-- The centered product sum still has only one term per point of the segment. -/
lemma sum_dev_mul (x : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∑ a ∈ range (Nat.lcm m n), dev x a m * dev x a n =
      ∑ j ∈ seg x, dev x j (Nat.gcd m n) := by
  have h (a : ℕ) : dev x a m * dev x a n =
      countMod x a m * dev x a n - ((⌊x⌋₊:ℝ)/m) * dev x a n := by
    rw [dev, sub_mul]
  simp_rw [h, sum_sub_distrib]
  rw [← mul_sum, sum_dev_zero x hn (Nat.dvd_lcm_right m n), mul_zero, sub_zero]
  simp_rw [count_eq, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_hit_dev x hm hn j

private lemma abs_dev_le_one (x : ℝ) (a : ℕ) {d : ℕ} (hd : 0 < d) :
    |dev x a d| ≤ 1 := by
  -- Use the integer endpoint in the progression estimate to match the centering exactly.
  have hs : seg (⌊x⌋₊:ℝ) = seg x := by simp [seg]
  simpa only [dev, countMod, hs] using count_mod_bound (Nat.cast_nonneg ⌊x⌋₊) a d hd

/-- The bound `x / lcm(m,n)` suffices even without exploiting further cancellation. -/
lemma cov_le_gcd {x : ℝ} (hx : 0 ≤ x) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    |cov x m n| ≤ x * ((Nat.gcd m n:ℝ) / ((m:ℝ)*n)) := by
  have hg := Nat.gcd_pos_of_pos_left n hm
  have hsum : |∑ j ∈ seg x, dev x j (Nat.gcd m n)| ≤ x := by
    refine (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun j _ ↦ abs_dev_le_one x j hg).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one, ColAux.card_seg]
    exact Nat.floor_le hx
  rw [cov, sum_dev_mul x hm hn, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.lcm m n))]
  refine (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)).trans_eq ?_
  rw [← gcd_lcm, ← mul_div_assoc, mul_comm x, mul_div_mul_left _ _ (by positivity)]

end E970.CovAux

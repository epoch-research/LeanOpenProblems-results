import Submission.RLargeDef
import Submission.Col

/-!
# Complete-period approximation on the fibres of `shift`

For a fixed start the `reads` test has period `V*d`. On any interval, the
centred sum therefore costs at most two incomplete periods. The fibres of
`shift U` in the initial block are such intervals, and only `O(R^0.03)`
of them occur. No arithmetic estimate on a complete period is needed.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol
open Real Finset Filter

namespace FlatAux

/-- Remove complete periods from a prefix until fewer than `M` terms remain. -/
private lemma prefix_bound {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ)
    (hper : ∀ r, f (M + r) = f r) (hzero : ∑ r ∈ range M, f r = 0)
    (hf : ∀ r, |f r| ≤ 1) (n : ℕ) : |∑ r ∈ range n, f r| ≤ (M:ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : M ≤ n
    · calc
        |∑ r ∈ range n, f r| = |∑ r ∈ range (n-M), f r| := by
          conv_lhs => rw [← Nat.add_sub_of_le hn, sum_range_add, hzero, zero_add]
          simp_rw [hper]
        _ ≤ (M:ℝ) := ih _ (by omega)
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      have h := sum_le_card_nsmul (range n) (fun r ↦ |f r|) 1 (fun r _ ↦ hf r)
      rw [nsmul_eq_mul, card_range, mul_one] at h
      exact h.trans (Nat.cast_le.mpr (by omega))

private def centered (η : ℤ) (V d : ℕ) (s : ℤ) (r : ℕ) : ℝ :=
  (if reads η V d r s then 1 else 0) - periodSum η V d s / (V*d:ℕ)

private lemma reads_period (η : ℤ) (V d r : ℕ) (s : ℤ) :
    reads η V d (V*d+r) s ↔ reads η V d r s := by
  simp only [reads, Nat.coprime_self_add_left, Nat.cast_add, add_mul, add_assoc,
    dvd_add_right (dvd_mul_right _ _)]

/-- Write the interval as a difference of two prefixes. Both discrepancies
are bounded by the length of a period. -/
private lemma interval_bound (η : ℤ) {V d : ℕ} (hM : 0 < V*d) (s : ℤ)
    {a b : ℕ} (hab : a ≤ b) :
    |∑ r ∈ Ico a b, centered η V d s r| ≤ 2 * ((V*d:ℕ):ℝ) := by
  have hMR : (0:ℝ) < (V*d:ℕ) := Nat.cast_pos.mpr hM
  have hper (r : ℕ) : centered η V d s (V*d+r) = centered η V d s r := by
    simp only [centered, reads_period]
  have hz : ∑ r ∈ range (V*d), centered η V d s r = 0 := by
    unfold centered
    rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, card_range, mul_one, mul_div_cancel₀ _ hMR.ne', periodSum, sub_self]
  have hlow : 0 ≤ periodSum η V d s / (V*d:ℕ) :=
    div_nonneg (Nat.cast_nonneg _) hMR.le
  have hhigh : periodSum η V d s / (V*d:ℕ) ≤ 1 := by
    rw [div_le_iff₀ hMR, one_mul, periodSum, Nat.cast_le]
    exact (card_filter_le _ _).trans_eq (card_range _)
  have hf (r : ℕ) : |centered η V d s r| ≤ 1 := by
    unfold centered
    rw [abs_le]
    split <;> constructor <;> linarith
  have h := prefix_bound hM _ hper hz hf
  rw [sum_Ico_eq_sub _ hab, two_mul]
  exact (abs_sub _ _).trans (add_le_add (h b) (h a))

/-- The inequalities for a ceiling, valid on both sides of zero. -/
private lemma shift_eq_iff {U z : ℤ} {r : ℕ} (hr : 0 < r) :
    shift U r = z ↔ (r:ℤ)*(z-1) < U ∧ U ≤ (r:ℤ)*z := by
  have lo : (r:ℤ)*(shift U r - 1) < U := by
    have h := neg_lt_rem U r hr
    unfold rem at h
    linarith
  have hi : U ≤ (r:ℤ)*shift U r := sub_nonpos.mp (rem_le U r hr)
  constructor
  · rintro rfl
    exact ⟨lo, hi⟩
  · rintro ⟨hzl, hzh⟩
    have hr' := Int.natCast_pos.mpr hr
    have h₁ := (mul_lt_mul_iff_right₀ hr').mp (lo.trans_le hzh)
    have h₂ := (mul_lt_mul_iff_right₀ hr').mp (hzl.trans_le hi)
    omega

/-- Each of the two inequalities in `shift_eq_iff` is linear in the
variable `r`, so it suffices to check them at the endpoints. -/
private lemma mem_between {R : ℝ} {U z : ℤ} {a b r : ℕ}
    (ha : a ∈ (initial R).filter (fun n ↦ shift U n = z))
    (hb : b ∈ (initial R).filter (fun n ↦ shift U n = z))
    (har : a ≤ r) (hrb : r ≤ b) :
    r ∈ (initial R).filter (fun n ↦ shift U n = z) := by
  obtain ⟨ha, haz⟩ := mem_filter.mp ha
  obtain ⟨hb, hbz⟩ := mem_filter.mp hb
  have ha0 := (mem_seg.mp (mem_sdiff.mp ha).1).1
  obtain ⟨hb0, hbR⟩ := mem_seg.mp (mem_sdiff.mp hb).1
  have hr := ha0.trans_le har
  refine mem_filter.mpr ⟨?_, (shift_eq_iff hr).mpr ?_⟩
  · refine mem_sdiff.mpr ⟨mem_seg.mpr ⟨hr, (Nat.cast_le.mpr hrb).trans hbR⟩, ?_⟩
    intro h
    exact (mem_sdiff.mp ha).2 (mem_seg.mpr ⟨ha0, (Nat.cast_le.mpr har).trans (mem_seg.mp h).2⟩)
  have hza := (shift_eq_iff ha0).mp haz
  have hzb := (shift_eq_iff hb0).mp hbz
  have har' : (a:ℤ) ≤ r := by exact_mod_cast har
  have hrb' : (r:ℤ) ≤ b := by exact_mod_cast hrb
  constructor
  · rcases le_total 0 (z-1) with h | h
    · exact (mul_le_mul_of_nonneg_right hrb' h).trans_lt hzb.1
    · exact (mul_le_mul_of_nonpos_right har' h).trans_lt hza.1
  · rcases le_total 0 z with h | h
    · exact hza.2.trans (mul_le_mul_of_nonneg_right har' h)
    · exact hzb.2.trans (mul_le_mul_of_nonpos_right hrb' h)

private lemma fiber_interval {R : ℝ} {U z : ℤ} (hz : z ∈ (initial R).image (shift U)) :
    ∃ a b : ℕ, a ≤ b ∧ (initial R).filter (fun r ↦ shift U r = z) = Ico a b := by
  let S := (initial R).filter (fun r ↦ shift U r = z)
  have h : S.Nonempty := filter_nonempty_iff.mpr (mem_image.mp hz)
  have ha := S.min'_mem h
  have hb := S.max'_mem h
  refine ⟨S.min' h, S.max' h + 1, (S.min'_le _ hb).trans (Nat.le_succ _), ?_⟩
  ext r
  rw [mem_Ico, Nat.lt_succ_iff]
  exact ⟨fun hr ↦ ⟨S.min'_le r hr, S.le_max' r hr⟩, fun hr ↦ mem_between ha hb hr.1 hr.2⟩

/-- On the initial block we have `|U| ≤ r * R^0.03`. Rounding the
quotient increases its absolute value by at most one. -/
private lemma shift_size {R : ℝ} (hR : 1 ≤ R) {U : ℤ} (hU : |(U:ℝ)| ≤ R^(1.03:ℝ))
    {r : ℕ} (hr : r ∈ initial R) : |(shift U r:ℝ)| ≤ R^(0.03:ℝ) + 1 := by
  obtain ⟨hseg, hn⟩ := mem_sdiff.mp hr
  have hr0 := (mem_seg.mp hseg).1
  have hrR : R < (r:ℝ) := lt_of_not_ge (fun h ↦ hn (mem_seg.mpr ⟨hr0, h⟩))
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hUr : |(U:ℝ)| ≤ (r:ℝ)*R^(0.03:ℝ) := by
    rw [show (1.03:ℝ) = 1 + 0.03 by norm_num, rpow_add hR0, rpow_one] at hU
    exact hU.trans (mul_le_mul_of_nonneg_right hrR.le (by positivity))
  obtain ⟨hl, hh⟩ := (shift_eq_iff hr0).mp (rfl : shift U r = shift U r)
  have hlo : (r:ℝ)*((shift U r:ℝ)-1) < U := by exact_mod_cast hl
  have hhi : (U:ℝ) ≤ (r:ℝ)*(shift U r:ℝ) := by exact_mod_cast hh
  rw [abs_le] at hUr ⊢
  constructor <;> apply (mul_le_mul_iff_right₀ (hR0.trans hrR)).mp <;> linarith

lemma shift_card {R : ℝ} (hR : 1 ≤ R) {U : ℤ} (hU : |(U:ℝ)| ≤ R^(1.03:ℝ)) :
    (((initial R).image (shift U)).card:ℝ) ≤ 5 * R^(0.03:ℝ) := by
  let K : ℤ := ⌊R^(0.03:ℝ) + 1⌋
  have hsub : (initial R).image (shift U) ⊆ Icc (-K) K := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
    obtain ⟨hlo, hhi⟩ := abs_le.mp (shift_size hR hU hr)
    have hl : -shift U r ≤ K := Int.le_floor.mpr (by rw [Int.cast_neg]; linarith)
    exact mem_Icc.mpr ⟨by omega, Int.le_floor.mpr hhi⟩
  have hk : 0 ≤ K := Int.floor_nonneg.mpr (by positivity)
  have hk' : (K:ℝ) ≤ R^(0.03:ℝ) + 1 := Int.floor_le _
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [← Int.cast_natCast, Int.card_Icc_of_le _ _ (by omega)]
  push_cast
  linarith [one_le_rpow hR (by norm_num : (0:ℝ) ≤ 0.03)]

/-- Charge the error `2 * V*d` once per distinct shift, not once per `r`. -/
private lemma flat_bound (R : ℝ) (U η : ℤ) (V d j : ℕ) (hM : 0 < V*d) :
    |freq R U η V d j -
      ∑ r ∈ initial R, periodSum η V d (shift U r - (V:ℤ)*j) / (V*d:ℕ)| ≤
      (((initial R).image (shift U)).card:ℝ) * (2 * ((V*d:ℕ):ℝ)) := by
  have he : freq R U η V d j =
      ∑ r ∈ initial R, if matchesAt U η V d r j then (1:ℝ) else 0 := by
    rw [freq, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [he, ← sum_sub_distrib]
  change |∑ r ∈ initial R, centered η V d (shift U r - (V:ℤ)*j) r| ≤ _
  have hmap (r : ℕ) (hr : r ∈ initial R) : shift U r ∈ (initial R).image (shift U) :=
    mem_image_of_mem _ hr
  rw [← sum_fiberwise_of_maps_to hmap]
  conv_rhs => rw [← nsmul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ ?_)
  intro z hz
  -- On this fibre, `s = z - V*j` is fixed throughout the interval.
  calc
    _ = |∑ r ∈ (initial R).filter (fun n ↦ shift U n = z),
            centered η V d (z - (V:ℤ)*j) r| := by
      apply congrArg abs
      refine sum_congr rfl fun r hr ↦ ?_
      rw [(mem_filter.mp hr).2]
    _ ≤ 2 * ((V*d:ℕ):ℝ) := by
      obtain ⟨a, b, hab, hS⟩ := fiber_interval hz
      rw [hS]
      exact interval_bound η hM _ hab

end FlatAux

/-- In total the discarded ends of periods cost at most `10 * R^0.07`,
which is eventually smaller than the stated square-root error. -/
theorem flat : Flat := by
  unfold Flat
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.43)).eventually (eventually_ge_atTop 10)]
    with R hR hlarge
  intro U η V d j hV hd hM hU
  have hR0 := zero_lt_one.trans_le hR
  refine (FlatAux.flat_bound R U η V d j (Nat.mul_pos hV hd)).trans ?_
  calc
    _ ≤ (5 * R^(0.03:ℝ)) * (2 * R^(0.04:ℝ)) :=
      mul_le_mul (FlatAux.shift_card hR hU) (mul_le_mul_of_nonneg_left hM (by norm_num))
        (by positivity) (by positivity)
    _ = 10 * (R^(0.03:ℝ) * R^(0.04:ℝ)) := by ring
    _ ≤ R^(0.43:ℝ) * (R^(0.03:ℝ) * R^(0.04:ℝ)) :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = Real.sqrt R := by
      rw [← rpow_add hR0, ← rpow_add hR0, sqrt_eq_rpow]
      norm_num

end E970.RatCol

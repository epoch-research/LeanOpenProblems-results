import Submission.Base
import Submission.RSmallDef
import Submission.RSWidthGeom
import Submission.Mixed
import Submission.PrEst

/-!
# Applying the mixed-model estimate to the strip widths

At scale `h + z`, the mixed-model upper bound has an additive error
`ε * (h + z)`. We apply it to positive superlevel sets of the widths and
integrate over levels. This saves a factor given by the maximum width, so
even when `h - l` is small compared with `h` the total error is acceptable.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol
open Real Finset Filter WidthGeom

/-- A nonempty superlevel set of positive height is an integer interval,
with endpoints still in the range for the interval estimate. -/
private lemma level_interval {l h t : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h) (ht : 0 < t)
    (hs : ((seg h).filter fun m ↦ t ≤ width l h m).Nonempty) :
    ∃ a b : ℕ, a ≤ b ∧ (b:ℝ) ≤ h ∧ ((seg h).filter fun m ↦ t ≤ width l h m) = Ioc a b := by
  let s := (seg h).filter fun m ↦ t ≤ width l h m
  let i := s.min' hs
  let k := s.max' hs
  have hiS : i ∈ s := s.min'_mem hs
  have hkS : k ∈ s := s.max'_mem hs
  have hi : 0 < i := (mem_seg.mp (mem_filter.mp hiS).1).1
  have hk : (k:ℝ) ≤ h := (mem_seg.mp (mem_filter.mp hkS).1).2
  have hik : i ≤ k := s.min'_le k hkS
  refine ⟨i-1, k, (Nat.sub_le i 1).trans hik, hk, ?_⟩
  ext j
  rw [mem_Ioc]
  constructor
  · intro hj
    have hij : i ≤ j := s.min'_le j hj
    exact ⟨(Nat.sub_lt hi zero_lt_one).trans_le hij, s.le_max' j hj⟩
  · rintro ⟨hj, hjk⟩
    have hij : i ≤ j := by omega
    exact mem_filter.mpr ⟨mem_seg.mpr ⟨hi.trans_le hij, (Nat.cast_le.mpr hjk).trans hk⟩,
      width_between hl hlh ht hi hij hjk (mem_filter.mp hiS).2 (mem_filter.mp hkS).2⟩

/-- Transfer a one-sided interval discrepancy bound to a weighted sum.
The width caps `w*h ≤ 2*(h-l)` and `w ≤ 1` combine to give a single
bound on `w*(h+z)`. -/
private lemma width_discrepancy {l h z ε : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h)
    (hz : 0 < z) (hε : 0 ≤ ε) (g : ℕ → ℝ)
    (hb : ∀ a b : ℕ, a ≤ b → (b:ℝ) ≤ h → (∑ m ∈ Ioc a b, g m) ≤ ε * (h+z)) :
    ∑ m ∈ seg h, g m * width l h m ≤ ε * (2*(h-l)+z) := by
  have hx : 0 < h+z := add_pos_of_nonneg_of_pos (hl.trans hlh) hz
  have hs (t : ℝ) (ht : 0 < t) : (∑ m ∈ seg h with t ≤ width l h m, g m) ≤ ε * (h+z) := by
    by_cases hS : ((seg h).filter fun m ↦ t ≤ width l h m).Nonempty
    · obtain ⟨a, b, hab, hbh, he⟩ := level_interval hl hlh ht hS
      rw [he]
      exact hb a b hab hbh
    · rw [not_nonempty_iff_eq_empty.mp hS, sum_empty]
      exact mul_nonneg hε hx.le
  let B := (2*(h-l)+z)/(h+z)
  have hB : 0 ≤ B := div_nonneg (by linarith) hx.le
  have hw (m : ℕ) (_ : m ∈ seg h) : 0 ≤ width l h m ∧ width l h m ≤ B := by
    refine ⟨le_max_left _ _, (le_div_iff₀ hx).mpr ?_⟩
    rw [mul_add]
    exact add_le_add (width_mul_le hl hlh m) (mul_le_of_le_one_left hz.le (width_le_one l h m))
  refine (sum_weighted_le (seg h) g (width l h) hB hw hs).trans_eq ?_
  dsimp only [B]
  rw [mul_assoc, mul_div_cancel₀ _ hx.ne']

/-- The normalized logarithmic mixed weight contributes at most `0.70` per
unit of length, up to an additive error uniform in the strip endpoints. -/
theorem weighted_width : WeightedWidth := by
  have hm : MixBound := E970.mix_bound E970.mix_euler E970.mert_prod
  filter_upwards [hm 0.0001 (by norm_num), eventually_ge_atTop 2000] with z hmix hz
  intro D l h hl hlh
  have hz' : (2000:ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0:ℝ) < z := by linarith
  -- Center the summand so that only the additive error remains on intervals.
  let g (m : ℕ) := mixWt z D m * log z - (1 + 0.0001)
  have hb (a b : ℕ) (hab : a ≤ b) (hbh : (b:ℝ) ≤ h) :
      (∑ m ∈ Ioc a b, g m) ≤ 0.0001 * (h+z) := by
    have he : seg b \ seg a = Ioc a b := by
      ext m
      rw [Finset.mem_sdiff]
      simp only [seg, Nat.floor_natCast, mem_Ioc]
      omega
    have hu := hmix (h+z) (by linarith) D a b (Nat.cast_nonneg _) (Nat.cast_le.mpr hab)
      (hbh.trans (le_add_of_nonneg_right hz0.le))
    rw [he] at hu
    dsimp only [g]
    rw [sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub hab]
    linarith only [hu]
  have hw := width_discrepancy hl hlh hz0 (by norm_num : (0:ℝ) ≤ 0.0001) g hb
  have he : (∑ m ∈ seg h, g m * width l h m) =
      (∑ m ∈ seg h, mixWt z D m * width l h m) * log z -
        (1 + 0.0001) * ∑ m ∈ seg h, width l h m := by
    rw [sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    dsimp only [g]
    ring
  rw [he] at hw
  linarith only [hw, sum_width_le hl hlh, hlh, hz']

end E970.RatCol

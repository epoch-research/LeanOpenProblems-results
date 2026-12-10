import Submission.E773.ChartReindex10
import Submission.E773.ChartPair10
import Submission.E773.WeightedClip10

/-! # Two-heavy to one-heavy reduction on the true starred chart

The second heavy leg may be truncated: two signed slot values have subpower
multiplicity among all contributing records, not just among individual axes.
The `rootN` cutoff is a power of `Y`, so the loss can be as small a power of
`Y` as desired. The tested heavy leg is kept unchanged, as are its quadratic
correlations. -/
noncomputable section
namespace E773.Clip10
open Finset Filter Erdos773.SignedChart

/-- The four slots supplied as an array. -/
abbrev T (Y : ℕ) (w : Fin 4 → Wave) : ℂ := tradeForm Y (w 0) (w 1) (w 2) (w 3)

lemma clip_supported {Y : ℕ} {f : Wave} (hs : Supported Y f) (B : ℝ) :
    Supported Y (clip B f) := fun z hz ↦ clip_eq_zero_of_eq_zero (hs z hz)

lemma update_supported {Y : ℕ} {w : Fin 4 → Wave} (hs : ∀ i, Supported Y (w i))
    (j : Fin 4) {v : Wave} (hv : Supported Y v) :
    ∀ i, Supported Y ((Function.update w j v) i) := by
  intro i; by_cases h : i = j
  · simpa [h] using hv
  · simpa [Function.update_of_ne h] using hs i

lemma out_mem_rootBox (Y : ℕ) (p : Record) (hp : p ∈ records Y) (i : Fin 4) :
    out p i ∈ rootBox Y := by
  obtain ⟨ha, hb⟩ := mem_Icc.mp ((records_spec Y p hp).2.1 i)
  refine mem_erase.mpr ⟨Int.natAbs_pos.mp ha, mem_Icc.mpr ?_⟩
  apply abs_le.mp
  rw [← Int.natCast_natAbs]; exact_mod_cast hb

lemma rootBox_card_eq (Y : ℕ) : (rootBox Y).card = 2*rootN Y := by
  have hz : (0:ℤ) ∈ intBox (rootN Y) := mem_Icc.mpr ⟨by omega,by positivity⟩
  rw [rootBox,card_erase_of_mem hz,intBox, Int.card_Icc]
  omega

lemma sum_sq_le {Y : ℕ} {w : Wave} (hY : 0 < Y) (h : massSq Y w ≤ 1) :
    ∑ z ∈ rootBox Y, ‖w z‖^2 ≤ (rootN Y : ℝ) := by
  have hn : 0 < (rootN Y : ℝ) := by unfold rootN; positivity
  simpa only [one_mul] using (div_le_iff₀ hn).mp h

lemma sum_norm_le {Y : ℕ} {w : Wave} (hY : 0 < Y) (h : massSq Y w ≤ 1) :
    ∑ z ∈ rootBox Y, ‖w z‖ ≤ 2*(rootN Y : ℝ) := by
  obtain H := sum_mul_sq_le_sq_mul_sq (rootBox Y) (fun _ ↦ (1:ℝ)) (fun z ↦ ‖w z‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, rootBox_card_eq, Nat.cast_mul, Nat.cast_ofNat] at H
  have hsq := H.trans (mul_le_mul_of_nonneg_left (sum_sq_le hY h) (by positivity))
  nlinarith only [hsq, Nat.cast_nonneg (α:=ℝ) (rootN Y), sq_nonneg (rootN Y : ℝ)]

lemma eventual_record_bound (c : ℝ) (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop, ∀ i j : Fin 4, i≠j → ∀ a b : ℤ,
      (((records Y).filter (fun p => out p i = a ∧ out p j = b)).card : ℝ) ≤ (Y:ℝ)^c := by
  obtain ⟨N₀,hbound⟩ := eventually_atTop.mp (pair_marginal (c/100) (by positivity))
  filter_upwards [eventually_ge_atTop N₀] with Y hY
  have hN₀ : N₀ ≤ rootN Y := hY.trans (Nat.le_self_pow (by decide : 100 ≠ 0) _)
  intro i j hij a b
  refine (hbound (rootN Y) hN₀ (records Y) (records_spec Y) i j hij a b).trans_eq ?_
  unfold rootN; rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  congr 1; push_cast; ring

/-- Hard clipping of the second unbounded slot in the *normalized* starred
form. No assumptions about parity, flatness, or the prime count are needed.
In particular, the error preserves the tested function in slot `i`. -/
theorem normalized_clip (c : ℝ) (hc : 0 < c) : ∀ᶠ Y : ℕ in atTop,
    ∀ (w : Fin 4 → Wave) (i j : Fin 4), i ≠ j → (∀ k, Supported Y (w k)) →
      massSq Y (w i) ≤ 1 → massSq Y (w j) ≤ 1 →
      (∀ k, k ≠ i → k ≠ j → UnitBound (w k)) → ∀ B : ℝ, 0 < B →
      ‖T Y w - T Y (Function.update w j (clip B (w j)))‖ ≤
        2*(Y:ℝ)^c*((Y:ℝ)/(palette Y).card)^2/B := by
  filter_upwards [eventual_record_bound c hc,eventually_ge_atTop (1:ℕ)] with Y hpair hY
  intro w i j hij hs hi hj hu B hB
  rw [T, T, records_sum Y w hs, records_sum Y _ (update_supported hs j (clip_supported (hs j) B)),
    ← sub_div, norm_div]
  have herr := weighted_clip (records Y) out (rootBox Y) w i j hij
    (fun a _ b _ ↦ hpair i j hij a b)
    (fun p hp ↦ ⟨out_mem_rootBox Y p hp i,out_mem_rootBox Y p hp j⟩) hu hB
  have hn := sum_norm_le hY hi
  have he := sum_sq_le hY hj
  have herr' := herr.trans (show _ ≤ (Y:ℝ)^c*(2*rootN Y)*rootN Y/B by gcongr)
  refine (div_le_div_of_nonneg_right herr' (norm_nonneg _)).trans_eq ?_
  simp only [norm_mul, norm_pow, Complex.norm_natCast]
  have hr : rootN Y = Y * longU Y := by unfold rootN longU; ring
  have hU : (longU Y : ℝ) ≠ 0 := by unfold longU; positivity
  rw [hr, Nat.cast_mul, div_pow]; field_simp

end E773.Clip10

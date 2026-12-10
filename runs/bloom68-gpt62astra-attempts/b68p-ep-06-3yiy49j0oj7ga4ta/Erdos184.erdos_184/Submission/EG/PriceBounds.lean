import Submission.EG.FringeBounds

/-! Numerical slack for the combined plan and for the size of the quotient. -/
namespace EG.Price
open Filter

structure Margins (N : ℕ) : Prop where
  one : 1 ≤ N
  calls : 6 * (N : ℝ) + 6 * pw N 1560 + 3 * N ≤ pw N 1570
  short : 3 ≤ pw N 720
  load : 2 * (pw N 700 + 6 * pw N 844) + pw N 844 ≤ pw N 860
  pins : 2 * (pw N 740 + 3) ≤ pw N 998

private lemma scaled {a b : ℕ} (c : ℝ) (hab : a < b) :
    ∀ᶠ N : ℕ in atTop, c * pw N a ≤ pw N b := by
  have h : (a : ℝ) / 1000 < (b : ℝ) / 1000 :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by norm_num)
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ ((b : ℝ) / 1000 - (a : ℝ) / 1000)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop c, eventually_gt_atTop (0 : ℕ)] with N hc hn
  calc
    _ ≤ (N : ℝ) ^ ((b : ℝ) / 1000 - (a : ℝ) / 1000) * pw N a :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg N.cast_nonneg _)
    _ = _ := by unfold pw; rw [← Real.rpow_add (Nat.cast_pos.mpr hn), sub_add_cancel]

lemma eventually_margins : ∀ᶠ N : ℕ in atTop, Margins N := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), scaled 15 (by decide : 1560 < 1570),
    scaled 3 (by decide : 0 < 720), scaled 15 (by decide : 844 < 860),
    scaled 8 (by decide : 740 < 998)] with N hn hc hw hl hp
  have hN : (N : ℝ) ≤ pw N 1560 := calc
    _ = pw N 1000 := by norm_num [pw]
    _ ≤ _ := Fringe.pw_mono hn (by decide)
  have h1 : 1 ≤ pw N 740 := Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by norm_num : 0 ≤ (740 : ℝ)/1000)
  refine ⟨hn, ?_, ?_, ?_, ?_⟩
  · linarith only [hc, hN]
  · simpa [pw] using hw
  · linarith only [hl, Fringe.pw_mono hn (by decide : 700 ≤ 844)]
  · linarith only [hp, h1]

/-- Keeping the pins and adding three labels costs at most half the working set. -/
lemma Margins.saving {N s q m : ℕ} (h : Margins N) (hsN : s ≤ N)
    (hs : pw N 998 ≤ (s : ℝ)) (hq : (q : ℝ) ≤ pw N 740) (hm : m ≤ N - s + q + 3) :
    m < N ∧ (s : ℝ) ≤ 2 * ((N : ℝ) - m) := by
  have hmr := Nat.cast_le (α := ℝ).mpr hm
  simp only [Nat.cast_add, Nat.cast_sub hsN, Nat.cast_ofNat] at hmr
  have gap : (s : ℝ) ≤ 2 * ((N : ℝ) - m) := by linarith only [hmr, hq, h.pins, hs]
  have pos : 0 < pw N 998 := Real.rpow_pos_of_pos (Nat.cast_pos.mpr h.one) _
  exact ⟨Nat.cast_lt.mp (show (m : ℝ) < N by linarith only [gap, pos, hs]), gap⟩

end EG.Price

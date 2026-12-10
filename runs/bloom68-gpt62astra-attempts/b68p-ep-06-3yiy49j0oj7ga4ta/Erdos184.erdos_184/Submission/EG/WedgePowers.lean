import Submission.EG.DenseDefs

/-! Floor the real degree and width bounds. Eventually the number of full
bins fits in the degree budget, and the total number of reserved bins fits
in the `997` bound. -/
namespace EG.Wedge
open Filter

noncomputable def degreeCap (N : ℕ) : ℕ := ⌊2 * pw N 995⌋₊
noncomputable def widthCap (N : ℕ) : ℕ := ⌊pw N 700⌋₊

structure Margins (N : ℕ) : Prop where
  pos : 0 < widthCap N
  slots : pw N 1460 ≤ (degreeCap N : ℝ) * (widthCap N : ℝ)
  bins : ((4*degreeCap N+1 : ℕ) : ℝ) ≤ pw N 997
  width : (widthCap N : ℝ) ≤ pw N 700

theorem eventually_margins : ∀ᶠ N : ℕ in atTop, Margins N := by
  have ht : Tendsto (fun N : ℕ => pw N 2) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (2:ℝ)/1000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 9, eventually_ge_atTop (1 : ℕ)] with N hgap hn
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h0 := zero_lt_one.trans_le h1
  have one (a : ℕ) : 1 ≤ pw N a := Real.one_le_rpow h1 (by positivity : 0 ≤ (a:ℝ)/1000)
  have mul (a b : ℕ) : pw N a * pw N b = pw N (a+b) := by
    unfold pw; rw [← Real.rpow_add h0,Nat.cast_add,add_div]
  have slack (a b : ℕ) (hab : a+2 ≤ b) : 9 * pw N a ≤ pw N b := by
    calc
      _ ≤ pw N 2 * pw N a := mul_le_mul_of_nonneg_right hgap (zero_le_one.trans (one a))
      _ = pw N (2+a) := mul ..
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (show 2+a ≤ b by omega)) (by norm_num))
  have hd : pw N 995 ≤ (degreeCap N : ℝ) := by
    have hf : 2 * pw N 995 < (degreeCap N : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hf,one 995]
  have hw : pw N 465 ≤ (widthCap N : ℝ) := by
    have hf : pw N 700 < (widthCap N : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hf,slack 465 700 (by decide),one 465]
  have hd' : (degreeCap N : ℝ) ≤ 2 * pw N 995 := Nat.floor_le (by linarith only [one 995])
  refine ⟨Nat.cast_pos.mp ((zero_lt_one.trans_le (one 465)).trans_le hw), ?_, ?_,
    Nat.floor_le (zero_le_one.trans (one 700))⟩
  · calc
      pw N 1460 = pw N 995 * pw N 465 := (mul 995 465).symm
      _ ≤ _ := mul_le_mul hd hw (zero_le_one.trans (one 465)) (by positivity)
  · push_cast; linarith only [hd',one 995,slack 995 997 (by decide)]

end EG.Wedge

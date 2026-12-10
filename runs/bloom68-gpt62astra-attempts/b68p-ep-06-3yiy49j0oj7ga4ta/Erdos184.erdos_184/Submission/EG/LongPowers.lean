import Submission.EG.DenseDefs

/-! Rounding and exponent slack for the long phase. We keep a slightly
stronger call bound (exponent `1555`) until after charging the two sorts
of pins. -/
namespace EG.Long
open Filter

noncomputable def halfLen (N : ℕ) : ℕ := ⌊pw N 450 / 2⌋₊
noncomputable def len (N : ℕ) : ℕ := 2 * halfLen N
noncomputable def pinCap (N : ℕ) : ℕ := ⌈pw N 840⌉₊

structure Margins (N : ℕ) : Prop where
  k_pos : 0 < halfLen N
  K_pos : 0 < pw N 995
  P_pos : 0 < pinCap N
  cap : (pinCap N : ℝ) ≤ pw N 844
  width : (N : ℝ) ≤ pw N 600 * (len N : ℝ)
  calls : (N : ℝ)^2 ≤ pw N 1555 * (len N : ℝ)
  relax : pw N 1555 ≤ pw N 1560
  size : ((2*(N*len N) : ℕ) : ℝ) ≤ pw N 1460
  pins : 2*pw N 1555 + pw N 1460 ≤ pw N 720 * (pinCap N : ℝ)
  batches : 16*pw N 995*Real.log ((N : ℝ)^2+1) ≤ pw N 997

private lemma scaled (a b : ℕ) (c : ℝ) (h : a < b) :
    ∀ᶠ N : ℕ in atTop, c * pw N a ≤ pw N b := by
  have hab : (a:ℝ)/1000 < (b:ℝ)/1000 := div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by norm_num)
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^((b:ℝ)/1000-(a:ℝ)/1000)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop c, eventually_gt_atTop (0 : ℕ)] with N hc hn
  have hn' := Nat.cast_pos (α := ℝ).mpr hn
  calc
    _ ≤ (N:ℝ)^((b:ℝ)/1000-(a:ℝ)/1000) * pw N a :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hn'.le _)
    _ = _ := by rw [pw, ← Real.rpow_add hn', sub_add_cancel]; rfl

private lemma mul_pw {N : ℕ} (hn : 0 < (N : ℝ)) (a b : ℕ) :
    pw N a * pw N b = pw N (a+b) := by
  unfold pw; rw [← Real.rpow_add hn, Nat.cast_add, add_div]

lemma eventually_margins : ∀ᶠ N : ℕ in atTop, Margins N := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), scaled 0 450 4 (by decide),
    scaled 445 450 2 (by decide), scaled 840 844 2 (by decide),
    scaled 1450 1460 2 (by decide), scaled 1555 1560 3 (by decide),
    scaled 996 997 48000 (by decide)] with N hn h4 hround hcap hsize hpin hbat
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ N := by linarith
  have h0 := zero_lt_one.trans_le h1
  have pos (a : ℕ) : 0 < pw N a := Real.rpow_pos_of_pos h0 _
  have mono {a b : ℕ} (hab : a ≤ b) : pw N a ≤ pw N b :=
    Real.rpow_le_rpow_of_exponent_le h1 (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by norm_num))
  have p1 : pw N 1000 = (N:ℝ) := by norm_num [pw]
  have p2 : pw N 2000 = (N:ℝ)^2 := by norm_num [pw]
  have h4' : 4 ≤ pw N 450 := by simpa [pw] using h4
  have hf := Nat.lt_floor_add_one (pw N 450 / 2)
  change pw N 450 / 2 < (halfLen N : ℝ) + 1 at hf
  have hl : (len N : ℝ) = 2*(halfLen N : ℝ) := by simp [len]
  have hlo : pw N 445 ≤ (len N : ℝ) := by linarith
  have hhi : (len N : ℝ) ≤ pw N 450 := by
    rw [hl]; have hh : (halfLen N : ℝ) ≤ pw N 450 / 2 := Nat.floor_le (by positivity [pos 450])
    linarith
  have hk : 0 < halfLen N := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hf; linarith
  have hpl : pw N 840 ≤ (pinCap N : ℝ) := Nat.le_ceil _
  have hph : (pinCap N : ℝ) < pw N 840 + 1 := Nat.ceil_lt_add_one (pos 840).le
  have hpo : 1 ≤ pw N 840 := Real.one_le_rpow h1 (by norm_num : 0 ≤ (840:ℝ)/1000)
  refine ⟨hk,pos 995,by exact_mod_cast (pos 840).trans_le hpl,by linarith,?_,?_,mono (by decide),?_,?_,?_⟩
  · calc
      (N:ℝ) = pw N 555 * pw N 445 := ((mul_pw h0 555 445).trans p1).symm
      _ ≤ _ := mul_le_mul (mono (by decide)) hlo (pos _).le (pos _).le
  · calc
      (N:ℝ)^2 = pw N 1555 * pw N 445 := ((mul_pw h0 1555 445).trans p2).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (pos _).le
  · calc
      _ = 2 * ((N:ℝ) * (len N : ℝ)) := by push_cast; rfl
      _ ≤ 2 * ((N:ℝ) * pw N 450) := by gcongr
      _ = 2 * pw N 1450 := by rw [← p1, mul_pw h0]
      _ ≤ _ := hsize
  · calc
      _ ≤ 3 * pw N 1555 := by linarith only [mono (by decide : 1460 ≤ 1555)]
      _ ≤ pw N 1560 := hpin
      _ = pw N 720 * pw N 840 := (mul_pw h0 720 840).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hpl (pos _).le
  · have hpoly : (N:ℝ)^2+1 ≤ (N:ℝ)^3 := by
      nlinarith [mul_nonneg (sq_nonneg (N:ℝ)) (sub_nonneg.mpr h2), sq_nonneg ((N:ℝ)-1)]
    have hlog := Real.log_le_log (by positivity) hpoly
    rw [Real.log_pow] at hlog
    have hlogN := Real.log_natCast_le_rpow_div N (by norm_num : (0:ℝ) < 1/1000)
    have hlogN' : Real.log (N:ℝ) ≤ pw N 1 / (1/1000) := by simpa [pw] using hlogN
    have hlog' : Real.log ((N:ℝ)^2+1) ≤ 3000 * pw N 1 := by norm_num at hlog; linarith only [hlog,hlogN']
    calc
      _ ≤ 16*pw N 995*(3000*pw N 1) := mul_le_mul_of_nonneg_left hlog' (by linarith only [pos 995])
      _ = 48000 * (pw N 995 * pw N 1) := by ring
      _ = 48000 * pw N 996 := by rw [mul_pw h0]
      _ ≤ _ := hbat

end EG.Long

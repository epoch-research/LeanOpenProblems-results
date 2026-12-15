import Submission.TypeISieve

namespace Erdos1057
open Finset

theorem label_loss {P D X : ℕ} (v : LabelData D X) (hP : 10000 ≤ P) (hX : D ≤ X)
    (hlog : 1 + Real.log X ≤ (P:ℝ)) (hk : v.k + 1 ≤ P) (hR : v.R = P^12)
    (he : v.ε = 1 / (P:ℝ)^60) (hAB : v.A * v.B ≤ X * P)
    (hAJ : (P:ℝ)^100 * (v.T * v.A * v.J + D) ≤ X)
    (hf : labelNorm v.A v.f ≤ (P:ℝ) * v.A) (hu : labelNorm v.J v.u ≤ (P:ℝ) * v.J)
    (hf2 : (∑ a ∈ Ico 1 (v.A+1), ‖v.f a‖^2) ≤ (P:ℝ) * v.A)
    (hg2 : (∑ b ∈ Ico 1 (v.B+1), ‖divisorLabel v.J v.u b‖^2) ≤ (P:ℝ) * v.B) :
    10000 * (1 + Real.log X)^2 * v.loss ≤ (X:ℝ) := by
  have hP' : (10000:ℝ) ≤ P := by exact_mod_cast hP
  have hp1 : (1:ℝ) ≤ P := le_trans (by norm_num) hP'
  have hp : (0:ℝ) < P := zero_lt_one.trans_le hp1
  have hDX := Real.log_le_log (Nat.cast_pos.mpr v.hD) (Nat.cast_le.mpr hX)
  have hd : 1 + Real.log D ≤ (P:ℝ) := (add_le_add le_rfl hDX).trans hlog
  have hd0 : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D from v.hD))
  have hx0 : 0 ≤ Real.log X := hd0.trans hDX
  -- The two second moments give a saving of eight powers after division by R.
  have hcut : cutCost D v.A v.B v.k v.f (divisorLabel v.J v.u) / v.R ≤
      2 * (X:ℝ) / (P:ℝ)^8 := by
    have hk' : (v.k:ℝ) + 1 ≤ P := by exact_mod_cast hk
    have hAB' : (v.A:ℝ) * v.B ≤ (X:ℝ) * P := by exact_mod_cast hAB
    unfold cutCost
    rw [hR, Nat.cast_pow]
    calc
      _ ≤ (P:ℝ) * P * (v.B * ((P:ℝ) * v.A) + v.A * ((P:ℝ) * v.B)) / (P:ℝ)^12 := by
        gcongr
      _ = 2 * (P:ℝ)^3 * ((v.A:ℝ) * v.B) / (P:ℝ)^12 := by ring
      _ ≤ 2 * (P:ℝ)^3 * ((X:ℝ) * P) / (P:ℝ)^12 := by gcongr
      _ = _ := by field_simp
  have hshort : shortCost v.A v.J X D v.R v.T v.ε v.f v.u ≤
      5 * (X:ℝ) / (P:ℝ)^36 := by
    have hT : 0 ≤ v.T := (Nat.cast_nonneg _).trans (v.hT D v.hD le_rfl)
    have hf0 : 0 ≤ labelNorm v.A v.f := sum_nonneg fun _ _ => norm_nonneg _
    have hu0 : 0 ≤ labelNorm v.J v.u := sum_nonneg fun _ _ => norm_nonneg _
    have hDmul : (D:ℝ) ≤ 4 * (P:ℝ)^14 * D := by
      apply le_mul_of_one_le_left (by positivity)
      linarith only [show (1:ℝ) ≤ (P:ℝ)^14 from one_le_pow₀ hp1]
    have hsmall : (P:ℝ)^14 * (v.T * v.A * v.J + D) ≤ X / (P:ℝ)^60 := by
      rw [le_div_iff₀' (by positivity), ← mul_assoc, ← pow_add]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1 (by decide : 60 + 14 ≤ 100))
        (by positivity)).trans hAJ
    unfold shortCost
    rw [hR, Nat.cast_pow, he]
    calc
      _ ≤ ((P:ℝ)^12)^2 * (4 * (P:ℝ)^12 * v.T * ((P:ℝ) * v.A) * ((P:ℝ) * v.J) +
          (X * (1 / (P:ℝ)^60) + 4 * (P:ℝ)^14 * D)) := by gcongr
      _ = (P:ℝ)^24 * (4 * ((P:ℝ)^14 * (v.T * v.A * v.J + D)) + X / (P:ℝ)^60) := by ring
      _ ≤ (P:ℝ)^24 * (4 * (X / (P:ℝ)^60) + X / (P:ℝ)^60) := by gcongr
      _ = _ := by field_simp; ring
  have hprefix : v.loss ≤ 2 * (P:ℝ) *
      (5 * (X:ℝ) / (P:ℝ)^36 * P + 2 * (X:ℝ) / (P:ℝ)^8) := by
    unfold LabelData.loss prefixCost
    refine le_trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul hshort hd (by positivity) (by positivity)) hcut) (by positivity)) ?_
    gcongr
  -- Put both contributions over the same denominator.
  have hdrop : 5 * (X:ℝ) / (P:ℝ)^36 * P ≤ 5 * (X:ℝ) / (P:ℝ)^8 := by
    calc
      _ = 5 * (X:ℝ) / (P:ℝ)^35 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hp1 (by decide))
  refine le_trans (mul_le_mul_of_nonneg_left hprefix (by positivity)) ?_
  calc
    _ ≤ 10000 * (P:ℝ)^2 * (2 * (P:ℝ) *
        (5 * (X:ℝ) / (P:ℝ)^8 + 2 * (X:ℝ) / (P:ℝ)^8)) := by gcongr
    _ = 140000 * (X:ℝ) / (P:ℝ)^5 := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_iff₀' (pow_pos hp 5)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (show (140000:ℝ) ≤ (10000:ℝ)^5 by norm_num).trans (by gcongr)

end Erdos1057

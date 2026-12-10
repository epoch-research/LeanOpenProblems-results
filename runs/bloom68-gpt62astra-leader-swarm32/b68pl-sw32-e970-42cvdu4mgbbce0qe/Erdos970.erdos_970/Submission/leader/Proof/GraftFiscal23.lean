import Submission.Proof.Graft23
import Submission.Proof.Radii20

/-! A polylogarithmic layer cutoff that pays for the three truncation errors. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Graft23
open Filter Real
open Host20 (cut safe upper)
noncomputable section

/-- Cut off the two gcd/Möbius layer indices at this height. -/
def layerCut (Y b : ℝ) : ℕ := ⌊(log Y) ^ (2 * b + 8)⌋₊

/-- The radius and layer inequalities, together with the total truncation fee. -/
structure Budget (Y b c δ ε : ℝ) : Prop where
  cut_pos : 0 < cut Y b
  cut_safe : cut Y b ≤ safe Y
  safe_upper : safe Y ≤ upper Y b
  layer_pos : 0 < layerCut Y b
  layer_le_upper : layerCut Y b ≤ upper Y b
  j_le_layer : upper Y b / (cut Y b + 1) ≤ layerCut Y b
  layer_log_le : (layerCut Y b : ℝ) ≤ (log Y) ^ (2 * b + 8)
  layer_small : (layerCut Y b : ℝ) < Y ^ δ
  total_fee : 3 * fee (cut Y b) (upper Y b) (layerCut Y b) c ≤ ε * Y

private lemma logPower_lt {s : ℝ} (d : ℝ) (hs : 0 < s) :
    ∀ᶠ Y : ℝ in atTop, (log Y) ^ d < Y ^ s := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (isLittleO_log_rpow_rpow_atTop d hs).bound (by norm_num : (0 : ℝ) < 1 / 2)] with Y hY h
  have hp := rpow_pos_of_pos (zero_lt_one.trans hY) s
  simp only [Real.norm_of_nonneg (rpow_nonneg (log_nonneg hY.le) d),
    Real.norm_of_nonneg hp.le] at h
  linarith

/-- The two logarithmic factors need only the crude common bound `2 * log Y`. -/
private lemma size_bounds {Y c : ℝ} {X R : ℕ} (hc : 0 < c) (hX : 0 < X) (hXR : X ≤ R)
    (hRY : (R : ℝ) ≤ Y) (hL : 1 ≤ log Y) :
    0 ≤ size X R c ∧ size X R c ≤ 4 * c * (log Y) ^ 2 := by
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X from hX)
  have hr : (0 : ℝ) < R := Nat.cast_pos.mpr (hX.trans_le hXR)
  have hq : 1 ≤ (R : ℝ) / X := (one_le_div hx).mpr (by exact_mod_cast hXR)
  have hrlog := log_natCast_nonneg R
  have h₁ : 0 ≤ log (1 + log R) := log_nonneg (by linarith)
  have h₂ := log_nonneg hq
  have hlogR := log_le_log hr hRY
  have h₁' : 1 + log (1 + log R) ≤ 2 * log Y := by
    linarith [log_le_sub_one_of_pos (x := 1 + log R) (by linarith)]
  have h₂' : 1 + log ((R : ℝ) / X) ≤ 2 * log Y := by
    linarith [log_le_log (div_pos hr hx) (div_le_self hr.le hx1)]
  unfold size
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ c * (2 * log Y) * (2 * log Y) := by gcongr
    _ = _ := by ring

/-- The cofactor range fits inside the layer cutoff, which costs at most `ε * Y`
for all three applications of `fee`. No bound on the retained sum is needed here. -/
theorem budget_eventually {b c δ ε : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, Budget Y b c δ ε := by
  have hlim : Tendsto (fun Y : ℝ ↦ (log Y) ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp tendsto_log_atTop
  filter_upwards [Host20.radii_eventually b hb, eventually_gt_atTop (0 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1, logPower_lt (2 * b + 8) (s := 1 / 2) (by norm_num),
    logPower_lt (2 * b + 8) hd, hlim.eventually_ge_atTop (768 * c ^ 2 / ε)]
    with Y rad hY hL1 hsqrt hsmall hcost
  let L := log Y
  let X := cut Y b
  let R := upper Y b
  let K := layerCut Y b
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr rad.cut_pos
  have hK : 1 ≤ K := (Nat.one_le_floor_iff _).mpr (one_le_rpow hL1 (by linarith))
  have hKle : (K : ℝ) ≤ L ^ (2 * b + 8) := Nat.floor_le (rpow_nonneg hL.le _)
  have hs : L ^ (2 * b + 8) ≤ √Y := by simpa only [sqrt_eq_rpow] using hsqrt.le
  refine ⟨rad.cut_pos, rad.cut_safe, rad.safe_upper, hK, (Nat.floor_le_floor hs).trans rad.safe_upper,
    ?_, hKle, hKle.trans_lt hsmall, ?_⟩
  · apply Nat.le_floor
    calc
      ((R / (X + 1) : ℕ) : ℝ) ≤ (R : ℝ) / ((X + 1 : ℕ) : ℝ) := Nat.cast_div_le
      _ ≤ (R : ℝ) / X := div_le_div_of_nonneg_left R.cast_nonneg hx (by exact_mod_cast Nat.le_succ X)
      _ ≤ L ^ (2 * b + 3) := rad.ratio
      _ ≤ L ^ (2 * b + 8) := rpow_le_rpow_of_exponent_le hL1 (by linarith)
  · have hR : (R : ℝ) ≤ √Y * L ^ b := Nat.floor_le (by positivity)
    have hRY : (R : ℝ) ≤ Y := calc
      _ ≤ √Y * L ^ b := hR
      _ ≤ √Y * √Y := mul_le_mul_of_nonneg_left
        ((rpow_le_rpow_of_exponent_le hL1 (by linarith : b ≤ 2 * b + 8)).trans hs) (sqrt_nonneg _)
      _ = Y := mul_self_sqrt hY.le
    obtain ⟨hs₀, hs₁⟩ := size_bounds hc rad.cut_pos (rad.cut_safe.trans rad.safe_upper) hRY hL1
    have hRsq : (R : ℝ) ^ 2 ≤ Y * (L ^ b) ^ 2 := calc
      _ ≤ (√Y * L ^ b) ^ 2 := pow_le_pow_left₀ R.cast_nonneg hR 2
      _ = _ := by rw [mul_pow, sq_sqrt hY.le]
    -- Flooring loses at most a factor of two since `K ≥ 1`.
    have hhalf : (L ^ b) ^ 2 * L ^ 8 / 2 ≤ (K : ℝ) := by
      have hpow : L ^ (2 * b + 8) = (L ^ b) ^ 2 * L ^ 8 := by
        rw [rpow_add hL, show 2 * b = b + b by ring, rpow_add hL, rpow_ofNat L 8, sq]
      rw [← hpow]
      have hfloor : L ^ (2 * b + 8) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    change 3 * fee X R K c ≤ ε * Y
    rw [fee, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (show 0 < K from hK) : (0 : ℝ) < K)]
    calc
      _ ≤ 3 * (8 * (4 * c * L ^ 2) ^ 2 * (Y * (L ^ b) ^ 2)) := by gcongr
      _ = (768 * c ^ 2) * (Y * (L ^ b) ^ 2 * L ^ 4 / 2) := by ring
      _ ≤ (L ^ 4 * ε) * (Y * (L ^ b) ^ 2 * L ^ 4 / 2) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hcost) (by positivity)
      _ = ε * Y * ((L ^ b) ^ 2 * L ^ 8 / 2) := by ring
      _ ≤ ε * Y * K := mul_le_mul_of_nonneg_left hhalf (mul_nonneg he.le hY.le)

end
end Erdos970.Graft23

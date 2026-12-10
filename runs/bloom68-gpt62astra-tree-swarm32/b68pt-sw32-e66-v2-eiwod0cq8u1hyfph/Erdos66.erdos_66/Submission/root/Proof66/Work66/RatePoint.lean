import Submission.Proof66.Work66.Stats
import Submission.Proof66.Research.Profile

/-! A uniform upper bound for the categorical mass at any dyadic shell. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Layout.Cells
open Real

/-- This bound is independent of the later or earlier mask sizes. -/
theorem profile_point {z n : ℕ} (hz : 0<z) (hzn : z≤n) :
    Erdos66Profile.w z ≤ Real.sqrt (3+Real.log n) / Real.sqrt z := by
  have hx : (0:ℝ)<z := by exact_mod_cast hz
  have hlog : Real.log (z:ℝ) ≤ Real.log n := Real.log_le_log hx (by exact_mod_cast hzn)
  have h2 := harmonic_le_one_add_log z
  have hh := Erdos66Profile.h_le_harmonic z
  have hh' : Erdos66Profile.h z ≤ 3+Real.log n := by
    have : 0 ≤ 2/((z:ℝ)+1) := by positivity
    linarith
  have bs := Erdos66Profile.b_sq z
  have bnon := (Erdos66Profile.b_pos z).le
  have hbe : Erdos66Profile.b z ≤ (Real.sqrt z)⁻¹ := by
    rw [le_inv_comm₀ (Erdos66Profile.b_pos z) (Real.sqrt_pos.mpr hx)]
    apply Real.sqrt_le_iff.mpr ⟨inv_nonneg.mpr bnon, ?_⟩
    rw [inv_pow, ← one_div, le_div_iff₀ (sq_pos_of_pos (Erdos66Profile.b_pos z))]
    nlinarith [sq_nonneg (Erdos66Profile.b z)]
  calc
    _ ≤ (Real.sqrt z)⁻¹ * Real.sqrt (3+Real.log n) := mul_le_mul hbe (Real.sqrt_le_sqrt hh') (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

/-- Freezing inside the earlier cell loses at most a factor `sqrt 2` in the
upper bound: since `a≥M` the lower grid point is at least `a/2`. -/
theorem cellMass_dyadic {L : Layout} {i a X n : ℕ} (hx : 0<X) (hX : X≤a) (han : a≤n)
    (ha : L.M i ≤ a) :
    L.cellMass Erdos66Profile.w i (L.cell i a) ≤
      (L.P i:ℝ) * Real.sqrt ((2*(3+Real.log n))/(X:ℝ)) := by
  let z := L.cell i a * L.M i
  have hzpos : 0 < z := Nat.mul_pos (Nat.div_pos ha (L.M_pos _)) (L.M_pos _)
  have hzle : z≤a := Nat.div_mul_le_self _ _
  have hmz : L.M i ≤ z := by
    exact Nat.le_mul_of_pos_left _ (Nat.div_pos ha (L.M_pos _))
  have h2 : a ≤ 2*z := by
    have hh := Nat.div_add_mod' a (L.M i)
    change z+_ = _ at hh
    have := Nat.mod_lt a (L.M_pos i); omega
  have hXr : (0:ℝ)<X := by exact_mod_cast hx
  have hzr : (0:ℝ)<z := by exact_mod_cast hzpos
  have hA : 0 ≤ 3+Real.log n := by
    have : (1:ℝ) ≤ n := by exact_mod_cast (hzpos.trans_le (hzle.trans han))
    linarith [Real.log_nonneg this]
  have hs : Real.sqrt (3+Real.log n)/Real.sqrt z ≤ Real.sqrt ((2*(3+Real.log n))/(X:ℝ)) := by
    rw [← Real.sqrt_div hA]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ hzr hXr]
    have hd : (X:ℝ)≤2*(z:ℝ) := by exact_mod_cast hX.trans h2
    nlinarith [mul_le_mul_of_nonneg_left hd hA]
  change Erdos66Profile.w z * _ ≤ _
  rw [mul_comm (Erdos66Profile.w z)]
  exact mul_le_mul_of_nonneg_left ((profile_point hzpos (hzle.trans han)).trans hs) (by positivity)

end E66.Layout.Cells

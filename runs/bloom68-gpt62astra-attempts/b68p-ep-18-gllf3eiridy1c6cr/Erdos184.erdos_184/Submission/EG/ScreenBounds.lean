import Submission.EG.Toolbox

/-! # Integral slack for the star screen

A single bound on the number of high vertices on either side pays for all
three smallness conditions. One factor of `scale` is canceled from the edge
budget; only then do we compare the polylogarithmic rates.
-/

namespace EG.Screen

set_option exponentiation.threshold 2100

private theorem rate_le {k : ℕ} (hk : 2 ≤ k) :
    1000000*(1+3*k^12)*(1+10*k^500)*k^8 ≤ k^2000 := by
  have h : 0 < k := by omega
  have hb : 0 < k^12 := pow_pos h _
  have hs : 0 < k^500 := pow_pos h _
  have hc : 44000000 ≤ k^26 :=
    (by decide : 44000000 ≤ (2:ℕ)^26).trans (Nat.pow_le_pow_left hk _)
  calc
    _ ≤ 1000000*(4*k^12)*(11*k^500)*k^8 := by gcongr <;> omega
    _ = 44000000*k^12*k^500*k^8 := by ring
    _ ≤ k^26*k^12*k^500*k^8 := by gcongr
    _ = k^(26+12+500+8) := by simp only [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right h (by decide : 26+12+500+8 ≤ 2000)

/-- `M` may be the maximum of the two high-set cardinalities. No rounding
loss when the budget is smaller than a single high star. -/
theorem scale_budget {n scale M q : ℕ} (hk : 2 ≤ lg n) (hw : initialWidth n ≤ scale)
    (hm : scale^2*M ≤ q*scale*(lg n)^8) :
    1000000*(1+3*betaDen n)*(1+10*cleanWidth n)*M ≤ q := by
  let c := 1000000*(1+3*betaDen n)*(1+10*cleanWidth n)
  have hrate : c*(lg n)^8 ≤ scale := (rate_le hk).trans hw
  have hpos : 0 < scale := (pow_pos (by omega : 0 < lg n) 2000).trans_le hw
  have hM : scale*M ≤ q*(lg n)^8 := by
    apply Nat.le_of_mul_le_mul_left (c := scale) _ hpos
    simpa only [pow_two,Nat.mul_assoc,Nat.mul_left_comm scale q] using hm
  apply Nat.le_of_mul_le_mul_left (c := (lg n)^8) _ (pow_pos (by omega) _)
  calc
    (lg n)^8*(c*M) = (c*(lg n)^8)*M := (Nat.mul_left_comm ..).trans (Nat.mul_assoc ..).symm
    _ ≤ scale*M := Nat.mul_le_mul_right _ hrate
    _ ≤ _ := hM.trans_eq (Nat.mul_comm ..)

/-- Even the width needed on the reverse core cut is below the protected width. -/
theorem core_width {n scale : ℕ} (hk : 2 ≤ lg n) (hw : initialWidth n ≤ scale) :
    2*cleanWidth n ≤ scale^8/3 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).2
  have h : 6 ≤ (lg n)^3 := (by decide : 6 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_left hk _)
  calc
    2*cleanWidth n*3 = 6*(lg n)^500 := by unfold cleanWidth; omega
    _ ≤ (lg n)^3*(lg n)^500 := Nat.mul_le_mul_right _ h
    _ = (lg n)^(3+500) := (pow_add ..).symm
    _ ≤ initialWidth n := Nat.pow_le_pow_right (by omega) (by decide : 3+500 ≤ 2000)
    _ ≤ _ := hw.trans (Nat.le_self_pow (by decide) _)

end EG.Screen

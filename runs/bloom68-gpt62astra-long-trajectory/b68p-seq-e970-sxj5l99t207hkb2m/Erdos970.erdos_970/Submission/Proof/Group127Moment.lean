import Submission.Proof.Group127Bank

/-! # Paying the Packet126 erasure test without PNT

Normalizing on true targets only after a signal on *all* integers costs
at most `2/δ` in the divisor-receipt term. The finite-order width test
is consequently `b*(2j+2)<a` instead of `b*(2j+1)<a`; the original
scheduled constants have ample slack even for this stronger inequality. -/
namespace Erdos970.Research.Group127
open Finset Packet126 Real Filter
open scoped Topology
noncomputable section

theorem eventually_density_cost (r j t : ℕ) {b a e : ℝ} (hb : 0≤b) (order : e < (r*j:ℕ)/2)
    (width : b*(2*j+2)<a) : ∀ᶠ L : ℝ in atTop, ∀ Q U n : ℕ, 1<Q → 2*j ≤ Q → U ≤ Q^t → (Q:ℝ) ≤ L^e →
      L^(-b)*Q ≤ (n:ℝ) → momentBudget r ⌊sqrt L⌋₊ j Q U (2*Q) (1/(n:ℝ)) ≤
        L^(-b)*((⌊L^a⌋₊+1:ℕ)*(L^(-b))^(2*j)) := by
  let T : ℝ := (1+t*(2*j-1):ℕ)
  let J := 2*(j:ℝ)^(2*j*r)
  let η := a-b*(2*j+2)
  have ha : 0<η := sub_pos.mpr width
  filter_upwards [eventually_diagonal order,(tendsto_rpow_atTop ha).eventually_ge_atTop (J+2*T),eventually_ge_atTop (1:ℝ)] with L diag hbig hL
  intro Q U n hQ hj hU qle dens
  have h0 := zero_lt_one.trans_le hL
  have lb : 1 ≤ L^b := one_le_rpow hL hb
  have hJ : 0≤J := by dsimp [J]; positivity
  apply (density_budget (r:=r) (k:=⌊sqrt L⌋₊) (rpow_pos_of_pos h0 _) hQ hj hU dens).trans
  have dj : J*Q/(⌊sqrt L⌋₊:ℝ)^(r*j) ≤ J := by rw [mul_div_assoc]; exact mul_le_of_le_one_right hJ (diag Q qle)
  change J*Q/(⌊sqrt L⌋₊:ℝ)^(r*j) + (2/L^(-b))*T ≤ _
  calc _ ≤ J*L^b + (2/L^(-b))*T := add_le_add_left (dj.trans (le_mul_of_one_le_right hJ lb)) _
       _ = (J+2*T)*L^b := by rw [rpow_neg h0.le,div_inv_eq_mul]; ring
       _ ≤ L^η*L^b := mul_le_mul_of_nonneg_right hbig (rpow_nonneg h0.le _)
       _ = L^(-b)*(L^a*(L^(-b))^(2*j)) := by
         rw [← rpow_natCast (L^(-b)) (2*j),← rpow_mul h0.le,← rpow_add h0,← rpow_add h0,← rpow_add h0]; congr 1; dsimp [η]; push_cast; ring
       _ ≤ _ := by gcongr; exact_mod_cast (Nat.lt_floor_add_one (L^a)).le

/-- No change in `j`, `r`, or `M/8` in the no-PNT specialization. -/
theorem order_margins (M b : ℝ) (r : ℕ) (hM : 0<M) (hr : 0<r)
    (slots : 500*b ≤ r) (scale : 100*b<M) : let j := ⌈5*M/r⌉₊
      2*M < (r*j:ℕ)/2 ∧ b*(2*j+2)<M/8 := by
  have hj := (common_order_margins M b r hM hr slots scale).1
  let j := ⌈5*M/r⌉₊
  have rp : 0<(r:ℝ) := Nat.cast_pos.mpr hr
  have up : ((j:ℝ)-1)*r ≤ 5*M := (le_div_iff₀ rp).mp (by
    have := Nat.ceil_lt_add_one (show 0 ≤ 5*M/r by positivity); dsimp [j]; linarith)
  have one : 1 ≤ (j:ℝ) := Nat.one_le_cast.mpr (Nat.one_le_ceil_iff.mpr (by positivity))
  have h := mul_le_mul_of_nonneg_right slots (sub_nonneg.mpr one)
  change _ ∧ b*(2*(j:ℝ)+2)<M/8
  exact ⟨hj,by nlinarith only [up,scale,h]⟩

end
end Erdos970.Research.Group127

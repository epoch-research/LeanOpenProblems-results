import Submission.Proof.Owners128Scales
import Submission.Proof.Coherent128All

/-! # Numerical budget on the actual .47--.48 row. We discard all magnitudes
≤ N^.505 trivially: even after the head factor the small-prime axis fits there.
This simplifies the integral split, at the cost of using .50 instead of .515. -/
namespace Erdos970.Research.Affine128
open Real Filter Finset Supply126 Coherent128
noncomputable section

/-- Ordered first factors; the mild 0.12 bound needs no numerical log library. -/
theorem pair_bank : ∀ᶠ N : ℝ in atTop, recip (band N (24/100) (266/1000)) ≤ 12/100 := by
  filter_upwards [band_margin (a:=24/100) (b:=266/1000) (by norm_num) (by norm_num) (ε:=1/100) (by norm_num)] with N h
  have up := (abs_le.mp h).2
  have ell := log_le_sub_one_of_pos (by norm_num : 0<(266/1000:ℝ)/(24/100))
  linarith

/-- Scale bounds uniform before the side, translate and owner. -/
structure Room (N p H L z U X : ℝ) (J : ℕ) (K : ℝ) : Prop where
  big : 1<N
  logN : L=log N
  logs : 100≤L
  len : H=N/p
  Hlow : N^(52/100:ℝ)≤H
  Hhi : H≤N^(53/100:ℝ)
  richLoss : K*log L ≤ L/10
  cube : X<z^3
  pairTop : X≤(N^(266/1000:ℝ))^2
  swTop : X≤N^2
  height : X=H*(L^J)^2
  smallCost : 2*N^(505/1000:ℝ)+1 ≤ H/L^2
  trial : z*(N^(1/50:ℝ)) ≤ H

private theorem power_gap (D : ℕ) {s : ℝ} (sp : 0<s) (c : ℝ) : ∀ᶠ N : ℝ in atTop, c*(log N)^D ≤ N^s := by
  obtain ⟨k : ℕ,hk⟩ := exists_nat_ge (max c 1)
  have kp : (0:ℝ)<k := zero_lt_one.trans_le ((le_max_right ..).trans hk)
  filter_upwards [(isLittleO_log_rpow_rpow_atTop D sp).bound (one_div_pos.mpr kp),eventually_gt_atTop (1:ℝ)] with N h big
  have lp := (log_pos big).le; have np := (zero_lt_one.trans big).le
  simp only [rpow_natCast,norm_of_nonneg (pow_nonneg lp _),norm_of_nonneg (rpow_nonneg np _)] at h
  have HH := mul_le_mul_of_nonneg_left h kp.le
  calc
    _ ≤ (k:ℝ)*(log N)^D := mul_le_mul_of_nonneg_right ((le_max_left ..).trans hk) (pow_nonneg lp _)
    _ ≤ _ := HH.trans_eq (by field_simp)

theorem eventually_room (J : ℕ) (K : ℝ) : ∀ᶠ N : ℝ in atTop, ∀ p : ℝ, N^(47/100:ℝ)≤p → p≤N^(48/100:ℝ) →
    Room N p (N/p) (log N) (N^(24/100:ℝ)) (N^(1/200:ℝ)) ((N/p)*((log N)^J)^2) J K := by
  let c := max K 1; have cp : 0<c := zero_lt_one.trans_le (le_max_right ..)
  have rate := isLittleO_log_id_atTop.bound (show 0<1/(10*c) by positivity)
  filter_upwards [eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 100,tendsto_log_atTop.eventually rate,
    power_gap (J*2) (by norm_num : 0<(2/1000:ℝ)) 1,power_gap 2 (by norm_num : 0<(15/1000:ℝ)) 3] with N big hL slow hX hc
  let L := log N; have np := zero_lt_one.trans big; have lp := log_pos big
  have expA (r s t : ℝ) (h : r+s=t) : N^r*N^s=N^t := by rw [←rpow_add np,h]
  intro p plo phi; have pp := (rpow_pos_of_pos np _).trans_le plo
  have hlo : N^(52/100:ℝ)≤N/p := (le_div_iff₀ pp).mpr ((mul_le_mul_of_nonneg_left phi (rpow_nonneg np.le _)).trans_eq (by rw [expA _ _ 1 (by norm_num),rpow_one]))
  have hhi : N/p≤N^(53/100:ℝ) := (div_le_iff₀ pp).mpr ((mul_le_mul_of_nonneg_left plo (rpow_nonneg np.le _)).trans_eq' (by rw [expA _ _ 1 (by norm_num),rpow_one]))
  have e2 (a : ℝ) (k : ℕ) : (N^a)^k = N^(a*(k:ℝ)) := by rw [rpow_mul np.le,rpow_natCast]
  have ht : N/p*(L^J)^2 ≤ N^(532/1000:ℝ) := by
    rw [←pow_mul]; exact (mul_le_mul hhi ((one_mul _).symm.le.trans hX) (pow_nonneg lp.le _) (rpow_nonneg np.le _)).trans_eq (expA _ _ _ (by norm_num))
  have ll : 0≤log L := log_nonneg (by linarith)
  change ‖log L‖≤1/(10*c)*‖L‖ at slow
  rw [norm_of_nonneg ll,norm_of_nonneg lp.le] at slow
  have loss : K*log L ≤ L/10 := by
    apply (mul_le_mul_of_nonneg_right (le_max_left K 1) ll).trans
    exact (mul_le_mul_of_nonneg_left slow cp.le).trans_eq (by field_simp; rfl)
  refine ⟨big,rfl,hL,rfl,hlo,hhi,loss,ht.trans_lt ?_,ht.trans_eq ?_,ht.trans ?_,rfl,?_,?_⟩
  · rw [e2]; apply rpow_lt_rpow_of_exponent_lt big; norm_num
  · rw [e2]; norm_num
  · rw [← rpow_natCast N 2]; apply rpow_le_rpow_of_exponent_le big.le; norm_num
  · apply (le_div_iff₀ (sq_pos_of_pos lp)).mpr; apply le_trans _ hlo
    have v1 : 1≤N^(505/1000:ℝ) := one_le_rpow big.le (by norm_num)
    have hh := mul_le_mul_of_nonneg_left hc (rpow_nonneg np.le (505/1000:ℝ))
    rw [expA _ _ _ (by norm_num : (505/1000:ℝ)+15/1000=52/100)] at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_right v1 (sq_nonneg (log N))]
  · rw [←rpow_add np]; exact (rpow_le_rpow_of_exponent_le big.le (by norm_num : (24/100:ℝ)+1/50≤52/100)).trans hlo

end
end Erdos970.Research.Affine128

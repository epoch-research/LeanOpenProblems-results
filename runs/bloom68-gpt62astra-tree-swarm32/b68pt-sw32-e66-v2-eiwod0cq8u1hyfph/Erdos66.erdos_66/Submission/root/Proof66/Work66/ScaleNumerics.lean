import Submission.Proof66.Work66.Physical

/-! # Clock and period ratios for `ScaleControl`

A bounded number of slots contributes a negligible fraction of the log clock,
but already a single slot contributes a log gap tending to infinity. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Scheduled
open Filter
variable {cost : ℕ → ℕ} {G : Grid cost} {L : Layout}

/-- Any fixed offset has asymptotically unit log-clock ratio. -/
theorem scale_rise_offset (h : Scheduled G L) (d : ℕ) :
    Tendsto (fun i ↦ L.T (i+d) / L.T i) atTop (nhds 1) := by
  have h₁ := (h.near_entropy d).add_const 1
  rw [zero_add] at h₁
  refine h₁.congr' ?_
  filter_upwards [L.T_tendsto.eventually_gt_atTop 0] with i hi
  field_simp; ring

/-- Every new clock increment is at least `T_i/B_i`, and this tends to
infinity because eventually `B_i² ≤ i ≤ T_i` and `B_i → ∞`. -/
theorem scale_large (_h : Scheduled G L) :
    Tendsto (fun i ↦ L.T i / (G.B i : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.comp G.B_tendsto)
  filter_upwards [G.bigK] with i hi
  have h₁ : (G.B i)^2 ≤ i := calc
    (G.B i)^2 ≤ (G.B i + 1)^2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
    _ ≤ (G.B i + 1)^5 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
    _ ≤ G.k i := hi
    _ ≤ G.r i := G.k_le i
    _ ≤ i := G.r_le i
  apply (le_div_iff₀ (Nat.cast_pos.2 (G.B_pos i))).2
  change (G.B i : ℝ)*(G.B i : ℝ) ≤ L.T i
  refine le_trans ?_ (L.index_le_T i)
  exact_mod_cast (by simpa only [sq] using h₁ : G.B i * G.B i ≤ i)

/-- Log-period gap for any fixed positive offset. -/
theorem scale_gap_offset (h : Scheduled G L) (d : ℕ) (hd : 0 < d) :
    Tendsto (fun i ↦ L.T (i+d) - L.T i) atTop atTop := by
  obtain ⟨s,g⟩ := h.growth
  refine tendsto_atTop_mono' atTop ?_ h.scale_large
  filter_upwards [eventually_ge_atTop s] with i hi
  have hu := (g.lower i hi).trans (L.T_mono (show i+1 ≤ i+d by omega))
  simpa only [add_mul, one_mul, mul_comm (1 / (G.B i : ℝ)), mul_one_div,
    le_sub_iff_add_le, add_comm] using hu

/-- Therefore period ratios at any fixed positive offset go to zero. -/
theorem scale_period_ratio (h : Scheduled G L) (d : ℕ) (hd : 0 < d) :
    Tendsto (fun i ↦ (L.M i : ℝ)/(L.M (i+d) : ℝ)) atTop (nhds 0) := by
  have hg := h.scale_gap_offset d hd
  refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg)).congr ?_
  intro i
  simp only [Function.comp_apply, neg_sub, Real.exp_sub, Layout.T,
    Real.exp_log (Nat.cast_pos.2 (L.M_pos _))]

/-- First required scale separation. -/
theorem scale_lower (h : Scheduled G L) :
    Tendsto (fun i ↦ (L.M i : ℝ)/(L.M (i+2) : ℝ)) atTop (nhds 0) :=
  h.scale_period_ratio 2 (by decide)

/-- Second required scale separation. -/
theorem scale_upper (h : Scheduled G L) :
    Tendsto (fun i ↦ (L.M (i+2) : ℝ)/(L.N i : ℝ)) atTop (nhds 0) :=
  h.scale_lower.comp (tendsto_add_atTop_nat 2)

/-- Nine-stage ratio for the boundary log clock, if `t_i` is taken as `log N_i`. -/
theorem scale_rise_boundary (h : Scheduled G L) :
    Tendsto (fun i ↦ Real.log (L.N (i+9) : ℝ)/Real.log (L.N i : ℝ)) atTop (nhds 1) :=
  (h.scale_rise_offset 9).comp (tendsto_add_atTop_nat 4)

end E66.Scheduled

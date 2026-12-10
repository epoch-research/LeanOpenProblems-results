import Submission.RollRemoteMargin20

/-! # Divergence of the consecutive logarithmic epoch gaps -/

namespace Erdos66.Roll.Schedule20
open Filter Topology
variable {M : Model}

private theorem halfindex_le (H : Rates M) : ∀ᶠ t : ℕ in atTop, (t:ℝ)/2 ≤ ell M t := by
  filter_upwards [stage_index_bound H] with t ht
  change (t:ℝ)/2 ≤ s M (M.left t) at ht
  linarith [ell_eq H t, ell_le_two_s H t, ell_pos H t]

theorem ell_inf (H : Rates M) : Tendsto (ell M) atTop atTop := by
  apply tendsto_atTop.2
  intro y
  have ht : ∀ᶠ t : ℕ in atTop, 2*y ≤ (t:ℝ) := tendsto_atTop.mp tendsto_natCast_atTop_atTop _
  filter_upwards [ht, halfindex_le H] with t h1 h2
  linarith

theorem gap_inf (H : Rates M) : Tendsto (fun t => ell M (t+1) - ell M t) atTop atTop := by
  have hlog : Tendsto (fun t => Real.log (width M t)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp H.width_inf)
  apply tendsto_atTop.2
  intro y
  filter_upwards [tendsto_atTop.mp hlog (128*y),halfindex_le H,ell_mesh H,
    (tendsto_atTop.mp H.width_inf 2)] with t hy hindex hm hd
  have hd' : (2:ℝ) ≤ width M t := by exact_mod_cast hd
  have hdt : (width M t:ℝ) ≤ t := by exact_mod_cast (show t-M.left t ≤ t by omega)
  have hdpos : 0 < (width M t:ℝ) := by linarith
  have hlogpos := Real.log_nonneg (show 1 ≤ (width M t:ℝ) by linarith)
  have hθ : 0 ≤ theta M t := div_nonneg hlogpos (by positivity : 0 ≤ 32*(width M t:ℝ))
  have hθd : theta M t * width M t = Real.log (width M t)/32 := by
    unfold theta E66Aux20.Rolling.step; field_simp
  have hm' := mul_le_mul_of_nonneg_left (by linarith : (width M t:ℝ) ≤ 2*ell M t) hθ
  nlinarith [hm.1]


private theorem Npos (H : Rates M) (t : ℕ) : 0 < (M.N t:ℝ) := by
  have h := ell_pos H t
  by_contra! hh
  have hz : M.N t = 0 := by exact_mod_cast le_antisymm hh (Nat.cast_nonneg _)
  simp [ell,hz] at h

theorem succRatio_zero (H : Rates M) :
    Tendsto (fun t : ℕ => (M.N t:ℝ) / M.N (t+1)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (gap_inf H))
  apply h.congr
  intro t
  change Real.exp (-(ell M (t+1)-ell M t)) = _
  rw [neg_sub, Real.exp_sub,ell,ell,Real.exp_log (Npos H _),Real.exp_log (Npos H _)]

theorem prevRatio_zero (H : Rates M) :
    Tendsto (fun v : ℕ => (M.N (v-1):ℝ) / M.N v) atTop (𝓝 0) := by
  apply ((succRatio_zero H).comp (tendsto_sub_atTop_nat 1)).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with v hv
  change _ / (M.N (v-1+1):ℝ) = _
  rw [Nat.sub_add_cancel hv]

end Erdos66.Roll.Schedule20
#print axioms Erdos66.Roll.Schedule20.prevRatio_zero

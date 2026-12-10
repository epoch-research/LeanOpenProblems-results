import Submission.RollBounds20

/-! # Schedule bounds at actual old/target sites in the two remote estimates -/

namespace Erdos66.Roll.Schedule20
open Filter Topology Finset
variable {M : Model}

private theorem Npos' (H : Rates M) (t : ℕ) : 0 < (M.N t:ℝ) := by
  have h := ell_pos H t
  by_contra! hh
  have hz : M.N t = 0 := by exact_mod_cast le_antisymm hh (Nat.cast_nonneg _)
  simp [ell,hz] at h

private theorem logL_pos (H : Rates M) (t : ℕ) : 0 < Real.log (M.L t) := by
  rw [← eta_mul_ell H]; exact mul_pos (eta_pos H _) (ell_pos H _)

theorem ell_succ_le_two (H : Rates M) : ∀ᶠ v in atTop, ell M (v+1) ≤ 2*ell M v := by
  filter_upwards [ell_mesh H,theta_small H] with v hm hθ
  have h := mul_le_mul_of_nonneg_right hθ.2 (ell_pos H v).le
  nlinarith [hm.2]

/-- Uniform at `n` in epoch `v` and its large summand in epoch `s`. -/
theorem mid_mean_inputs (H : Rates M) : ∀ᶠ v in atTop, ∀ s : ℕ, v-1 ≤ s → s ≤ v →
    ∀ n : ℕ, M.N v ≤ n → n < M.N (v+1) →
      (∀ c∈M.wall s, (M.rad c)^2 ≤ M.L s) ∧
      ell M v /(512*((width M v:ℝ)+2)^2) ≤ Real.log n - Real.log (M.N (v-1)) ∧
      ell M v /(512*((width M v:ℝ)+2)^2) ≤ Real.log (M.L s) ∧ Real.log n ≤ 2*ell M v := by
  have hrad := eventually_of_second_window H (rad_sq_le_L H) 1
  have hgap := (tendsto_sub_atTop_nat 1).eventually (remote_gap_lower H)
  filter_upwards [hrad,hgap,ell_succ_le_two H,eventually_ge_atTop (1:ℕ)] with v hr hg he hv
  intro s hs hvs n hn hn'
  have hvp : v-1+1 = v := Nat.sub_add_cancel hv
  have h := hg s hs (hvp ▸ hvs)
  rw [hvp] at h
  have hnℝ : (M.N v:ℝ) ≤ n := by exact_mod_cast hn
  have hln1 : ell M v ≤ Real.log n := Real.log_le_log (Npos' H _) hnℝ
  have hln2 : Real.log n ≤ ell M (v+1) := Real.log_le_log ((Npos' H v).trans_le hnℝ) (by exact_mod_cast hn'.le)
  have hweak : ell M v /(512*((width M v:ℝ)+2)^2) ≤ ell M v /(256*((width M v:ℝ)+2)^2) := by
    apply div_le_div_of_nonneg_left (ell_pos H _).le (by positivity)
    nlinarith [sq_nonneg ((width M v:ℝ)+2)]
  exact ⟨hr s (by omega),hweak.trans (h.1.trans (sub_le_sub_right hln1 _)),hweak.trans h.2,hln2.trans he⟩

/-- Uniform margin for the old summand of a remote graph that is not tiny. -/
theorem mid_star_inputs (H : Rates M) : ∀ᶠ v in atTop,
    Real.log (M.N (v+1)) ≤ 2*Real.log (M.N v) ∧
    (∀ s : ℕ, s ≤ v → v ≤ s+1 → Real.log (M.L v) ≤ 2*Real.log (M.L s)) ∧
    ∀ r s : ℕ, r ≤ s → s ≤ v → v ≤ s+1 → M.L s < M.N (r+1) →
      ell M (r+1)-ell M r ≤ Real.log (M.L r)/4 ∧
      ell M v/(16*(width M v)) ≤ Real.log (M.L r) ∧ v-2*width M v-1 ≤ r := by
  have hL := eventually_of_second_window H ((logL_succ H).and (theta_small H)) 1
  have hr := eventually_of_second_window H (ell_succ_small_logL H) 1
  filter_upwards [hL,hr,ell_succ_le_two H,midremote_margin_floor H,midremote_linear H] with v hL hr h2 hw hlin
  refine ⟨h2,?_,?_⟩
  · intro s hs hvs
    have hp := logL_pos H s
    have hh := hL s (by omega)
    rcases (show v = s ∨ v = s+1 by omega) with h|h
    · rw [h]; linarith
    · rw [h]
      change Schedule20.s M (M.left (s+1)) ≤ 2*Schedule20.s M (M.left s)
      change 0 < Schedule20.s M (M.left s) at hp
      have hbound := mul_le_mul_of_nonneg_right hh.2.2 hp.le
      nlinarith [hh.1.2]
  · intro r s hrs hs hvs hR
    have hidx := (hw r s (hrs.trans hs) hs hvs hR).1
    exact ⟨hr r hidx, hlin r s (hrs.trans hs) hs hvs hR,hidx⟩

end Erdos66.Roll.Schedule20
#print axioms Erdos66.Roll.Schedule20.mid_mean_inputs
#print axioms Erdos66.Roll.Schedule20.mid_star_inputs

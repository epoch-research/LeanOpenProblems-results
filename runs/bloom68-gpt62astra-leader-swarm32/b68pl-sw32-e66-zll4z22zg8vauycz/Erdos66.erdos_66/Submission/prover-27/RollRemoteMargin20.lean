import Submission.RollQuant20

/-! # Transfer of log margins to all midremote old epochs, and index growth -/

namespace Erdos66.Roll.Schedule20
open Filter Topology
open scoped Topology
variable {M : Model}

private theorem eventually_width (H : Rates M) : ∀ᶠ t in atTop, 3 ≤ width M t :=
  tendsto_atTop.mp H.width_inf 3

private theorem lower_local (H : Rates M) : ∀ᶠ t in atTop,
    M.left (M.left t) ≤ t-2*width M t+1 ∧ t≤2*M.left t+1 := by
  filter_upwards [H.window,eventually_width H] with t hw hw3
  have hleft := M.left_le t
  have hvleft := M.left_le (M.left t)
  unfold width at hw hw3 ⊢
  have hh := (hw (M.left t) (le_refl _) (by omega)).2
  omega

/-- Can specialize any eventual estimate at all epochs `r` within `2*width + c` from the
    current ordinal, simultaneously. -/
theorem eventually_of_second_window (H : Rates M) {P : ℕ → Prop} (hP : ∀ᶠ r in atTop, P r)
    (c : ℕ) : ∀ᶠ t in atTop, ∀ r, t-2*width M t-c ≤ r → P r := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp hP
  filter_upwards [lower_local H, tendsto_atTop.mp (H.left_inf.comp H.left_inf) (R+c+2)]
    with t hl hr r hr'
  change R+c+2 ≤ M.left (M.left t) at hr
  exact hR r (by omega)

/-- The stage index is dominated by the bottom-prefix log (for summability). -/
theorem stage_index_bound (H : Rates M) : ∀ᶠ (t : ℕ) in atTop,
    (t:ℝ)/2 ≤ Real.log (M.L t) := by
  have hbase (t : ℕ) : 4^t ≤ M.U t := by
    induction t with
    | zero => simpa [Model.U] using (show 1 ≤ M.seed from M.seed_pos)
    | succ t ih =>
      rw [pow_succ, Model.U]
      apply Nat.mul_le_mul ih
      have h := (M.prime_p t).two_le
      have h' := M.b_pos t
      have h2 : 2 ≤ M.b t * M.p t := h.trans (Nat.le_mul_of_pos_left _ h')
      unfold Model.rad; nlinarith
  have hlog (i : ℕ) : (i:ℝ) * Real.log 4 ≤ Real.log (M.U i) := by
    have hp : 0 < (4:ℝ)^i := by positivity
    have hh := Real.log_le_log hp (by exact_mod_cast hbase i : (4:ℝ)^i ≤ M.U i)
    rwa [Real.log_pow] at hh
  have hFour : (4/3:ℝ) ≤ Real.log 4 := by
    have h : Real.log (4:ℝ) = 2*Real.log 2 := by
      rw [← show (2:ℝ)^2=4 by norm_num, Real.log_pow]
      norm_num
    linarith [Real.log_two_gt_d9]
  filter_upwards [lower_local H, eventually_ge_atTop (5:ℕ)] with t h hn
  have hh : (t:ℝ) ≤ 2*(M.left t:ℝ)+1 := by exact_mod_cast h.2
  have hh' : 2 ≤ (M.left t:ℝ) := by exact_mod_cast (by omega : 2 ≤ M.left t)
  have hls := hlog (M.left t)
  change _ ≤ Real.log (M.U _)
  nlinarith [mul_le_mul_of_nonneg_left hFour (Nat.cast_nonneg (M.left t) : (0:ℝ) ≤ _)]

private theorem mesh_le_two (H : Rates M) : ∀ᶠ r in atTop, ell M (r+1) ≤ 2*ell M r := by
  filter_upwards [theta_small H,ell_mesh H] with r hc h
  nlinarith [h.2,hc.2,ell_pos H r]

private theorem N_monotone_aux (H : Rates M) : Monotone M.N := by
  intro a b hab
  have he : ell M a ≤ ell M b := by
    rw [ell_eq H,ell_eq H]
    exact add_le_add (s_mono H hab) (s_mono H (H.mono hab))
  have hN (x : ℕ) : (0:ℝ) < M.N x := by
    by_contra! h
    have hz : M.N x = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
    have h' := ell_pos H x
    simp [ell,hz] at h'
  exact_mod_cast (Real.log_le_log_iff (hN _) (hN _)).mp he

theorem midremote_margin_floor (H : Rates M) : ∀ᶠ t in atTop,
    ∀ r s' : ℕ, r ≤ t → s' ≤ t → t ≤ s'+1 → M.L s' < M.N (r+1) →
      t-2*width M t-1 ≤ r ∧
      (width M t:ℝ)^(-(1/8:ℝ))/2 ≤ eta M r ∧
      (width M t:ℝ)^(-(1/8:ℝ))*ell M t/8 ≤ ell M r ∧
      (width M t:ℝ)^(-(1/4:ℝ))*ell M t/16 ≤ eta M r * ell M r := by
  have hall := eventually_of_second_window H
    (((eta_bounds H).and (mesh_le_two H)).and ((loc_midremote_index H).and (eventually_width H))) 1
  filter_upwards [hall] with t hall r s' hrt hst hts hL
  have hs' := hall s' (by omega)
  obtain ⟨⟨hes,hels⟩,hloc,hws⟩ := hs'
  have hwi := width_mono H hst
  have hr0 := hloc r (M.L s') (le_refl _) hL
  have hr1 : t-2*width M t-1 ≤ r := by omega
  have hr' := hall r hr1
  obtain ⟨⟨her,helr⟩,_,hwr⟩ := hr'
  have heM (i : ℕ) (hi : i≤t) (h3 : 3 ≤ width M i) :
      (width M t:ℝ)^(-(1/8:ℝ)) ≤ (width M i:ℝ)^(-(1/8:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < width M i))
      (by exact_mod_cast width_mono H hi) (by norm_num)
  let X := (width M t:ℝ)^(-(1/8:ℝ))
  have hx : 0 ≤ X := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have her' : X/2 ≤ eta M r := le_trans (div_le_div_of_nonneg_right (heM r hrt hwr) (by norm_num)) her.1
  have hes' : X/2 ≤ eta M s' := le_trans (div_le_div_of_nonneg_right (heM s' hst hws) (by norm_num)) hes.1
  have htell : ell M t ≤ 2 * ell M s' := by
    have hz : s' = t ∨ s'+1=t := by omega
    rcases hz with rfl|rfl
    · linarith [ell_pos H s']
    · exact hels
  have htL : eta M s' * ell M s' ≤ ell M (r+1) :=
    log_lower_of_nontiny H hL.le
  have h1 := mul_le_mul_of_nonneg_right hes' (ell_pos H s').le
  have h2 := mul_le_mul_of_nonneg_left htell hx
  have h3 : X*ell M t/8 ≤ ell M r := by linarith
  refine ⟨hr1,her',h3,?_⟩
  have h4 := mul_le_mul her' h3 (div_nonneg (mul_nonneg hx (ell_pos H t).le) (by norm_num)) (eta_pos H r).le
  have hsq : (width M t:ℝ)^(-(1/4:ℝ)) = X * X := by
    have htR : 0 < (width M t:ℝ) := by exact_mod_cast (by omega : 0 < width M t)
    rw [← Real.rpow_add htR]; norm_num
  rw [hsq]
  nlinarith

end Erdos66.Roll.Schedule20
#print axioms Erdos66.Roll.Schedule20.midremote_margin_floor

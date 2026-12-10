import Submission.Base
import Submission.Window20

/-! # Logarithmic schedule inequalities for the concrete rolling model -/

namespace Erdos66.Roll.Schedule20
open Filter Topology
open scoped Topology
open E66Aux20.Rolling (step)

/-- Number of active factors, equal to the desired width after the initial prefix. -/
def width (M : Model) (t : ℕ) := t - M.left t
noncomputable def s (M : Model) (t : ℕ) : ℝ := Real.log (M.U t)
noncomputable def ell (M : Model) (t : ℕ) : ℝ := Real.log (M.N t)
noncomputable def eta (M : Model) (t : ℕ) : ℝ := Real.log (M.L t) / ell M t
noncomputable def theta (M : Model) (t : ℕ) : ℝ := step (width M t)

/-- Primitive scheduling hypotheses produced by the slow clock and radix-generating
    power-interval prime recipe. They only concern sizes, not signs/curves/probabilities. -/
structure Rates (M : Model) : Prop where
  seed_big : 1 < M.seed
  mono : Monotone M.left
  left_step : ∀ t, M.left (t+1) ≤ M.left t + 1
  left_inf : Tendsto M.left atTop atTop
  width_inf : Tendsto (width M) atTop atTop
  window : ∀ᶠ t in atTop, ∀ c, M.left t ≤ c → c<t →
    width M c ≤ width M t ∧ width M t ≤ width M c + 1
  increment : ∀ᶠ t in atTop, (1+theta M t) * s M t ≤ s M (t+1) ∧
      s M (t+1) ≤ (1+2*theta M t) * s M t

variable {M : Model}

private theorem U_mono : Monotone M.U := by
  apply monotone_nat_of_le_succ
  intro t
  have h := (M.prime_p t).pos
  have h' := M.b_pos t
  have h1 : 0 < M.rad t := by unfold Model.rad; positivity
  simpa [Model.U] using Nat.mul_le_mul_left (M.U t) h1

private theorem pos_s (H : Rates M) (t : ℕ) : 0 < s M t := by
  have h := U_mono (M:=M) (Nat.zero_le t)
  rw [Model.U] at h
  apply Real.log_pos
  exact_mod_cast H.seed_big.trans_le h

theorem s_mono (_H : Rates M) : Monotone (s M) := by
  intro i j h
  apply Real.log_le_log _ (by exact_mod_cast U_mono (M:=M) h)
  have hp := U_mono (M:=M) (Nat.zero_le i)
  rw [Model.U] at hp
  exact_mod_cast M.seed_pos.trans_le hp

theorem ell_eq (_H : Rates M) (t : ℕ) : ell M t = s M t + s M (M.left t) := by
  have hpos (i : ℕ) : (0:ℝ)<M.U i := by
    have hb := U_mono (M:=M) (Nat.zero_le i)
    exact_mod_cast M.seed_pos.trans_le (by simpa [Model.U] using hb)
  simp only [ell, Model.N, Model.L, Nat.cast_mul, s, Real.log_mul (hpos t).ne' (hpos _).ne']

theorem ell_pos (H : Rates M) (t : ℕ) : 0 < ell M t := by
  rw [ell_eq H]; exact add_pos (pos_s H _) (pos_s H _)

theorem eta_pos (H : Rates M) (t : ℕ) : 0 < eta M t := div_pos (pos_s H _) (ell_pos H _)

theorem eta_mul_ell (H : Rates M) (t : ℕ) : eta M t * ell M t = Real.log (M.L t) :=
  div_mul_cancel₀ _ (ell_pos H _).ne'

private theorem widths_evt {H : Rates M} (n : ℕ) : ∀ᶠ t in atTop, n ≤ width M t :=
  (tendsto_atTop.mp H.width_inf n)

private theorem inc_window (H : Rates M) : ∀ᶠ t in atTop, ∀ c, M.left t ≤ c →
      (1+theta M c) * s M c ≤ s M (c+1) ∧ s M (c+1) ≤ (1+2*theta M c)*s M c := by
  obtain ⟨C,hC⟩ := eventually_atTop.mp H.increment
  filter_upwards [tendsto_atTop.mp H.left_inf C] with t ht c hc
  exact hC c (ht.trans hc)

private theorem left_eq_sub (M : Model) (t : ℕ) : M.left t = t - width M t := by
  unfold width
  have := M.left_le t
  omega

/-- The lower inactive prefix has logarithmic volume `eta * ell`. -/
theorem eta_bounds (H : Rates M) : ∀ᶠ t in atTop,
    (width M t:ℝ)^(-(1/8:ℝ))/2 ≤ eta M t ∧ eta M t ≤ (width M t:ℝ)^(-(1/128:ℝ)) := by
  filter_upwards [widths_evt (H:=H) 3, H.window, inc_window H] with t hm hwin hinc
  have hw := E66Aux20.Rolling.window_ratio_of_length (width M) (t:=t) (pos_s H) hm
    (Nat.sub_le _ _) (by simpa only [← left_eq_sub] using hwin) (by
      intro c hc _
      exact hinc c (by rwa [← left_eq_sub] at hc))
  rw [← left_eq_sub] at hw
  change _ ≤ s M (M.left t) / ell M t ∧ s M (M.left t)/ell M t ≤ _
  rw [ell_eq H]
  have h := s_mono H (M.left_le t)
  have hlt := pos_s H (M.left t)
  have ht := pos_s H t
  have hn1 : s M (M.left t)/s M t/2 ≤ s M (M.left t)/(s M t+s M (M.left t)) := by
    rw [div_div]
    gcongr; linarith
  constructor
  · exact (div_le_div_of_nonneg_right hw.1 (by norm_num)).trans hn1
  · exact le_trans (div_le_div_of_nonneg_left hlt.le ht (by linarith)) hw.2

end Erdos66.Roll.Schedule20

namespace Erdos66.Roll.Schedule20
open Filter Topology
open scoped Topology
variable {M : Model}

theorem eta_zero (H : Rates M) : Tendsto (eta M) atTop (𝓝 0) := by
  have hu := (tendsto_rpow_neg_atTop (show 0 < (1/128:ℝ) by norm_num)).comp
      (tendsto_natCast_atTop_atTop.comp H.width_inf)
  exact squeeze_zero' (Eventually.of_forall fun t ↦ (eta_pos H t).le)
    ((eta_bounds H).mono fun _ h ↦ h.2) hu

theorem theta_div_eta_zero (H : Rates M) :
    Tendsto (fun t ↦ theta M t / eta M t) atTop (𝓝 0) := by
  have ht := E66Aux20.Rolling.tendsto_step_div_margin.comp H.width_inf
  have ha : Tendsto (fun t ↦ (E66Aux20.Rolling.step (width M t) /
       (width M t:ℝ)^(-(1/8:ℝ)))*2) atTop (𝓝 0) := by simpa using ht.mul_const 2
  have hθ : ∀ᶠ t in atTop, 0 ≤ theta M t := by
    filter_upwards [widths_evt (H:=H) 1] with t ht
    have hR : 1 ≤ (width M t:ℝ) := by exact_mod_cast ht
    exact div_nonneg (Real.log_nonneg hR) (by positivity)
  apply squeeze_zero' (hθ.mono fun t h ↦ div_nonneg h (eta_pos H t).le) _ ha
  filter_upwards [eta_bounds H, hθ, widths_evt (H:=H) 1] with t he hθ hm
  have hRp : 0 < (width M t:ℝ) := by exact_mod_cast hm
  have hp := Real.rpow_pos_of_pos hRp (-(1/8:ℝ))
  calc
    _ ≤ theta M t / ((width M t:ℝ)^(-(1/8:ℝ))/2) :=
      div_le_div_of_nonneg_left hθ (by positivity) he.1
    _ = _ := by unfold theta; ring

theorem theta_small (H : Rates M) :
    ∀ᶠ t in atTop, 0 ≤ theta M t ∧ 4 * theta M t ≤ 1 := by
  filter_upwards [widths_evt (H:=H) 2] with t ht
  have hp : 0 < (width M t:ℝ) := by exact_mod_cast (by omega : 0 < width M t)
  have hR : 1 ≤ (width M t:ℝ) := by exact_mod_cast (by omega : 1 ≤ width M t)
  have hl := Real.log_nonneg hR
  have hu := Real.log_le_sub_one_of_pos hp
  unfold theta E66Aux20.Rolling.step
  constructor
  · positivity
  · rw [← mul_div_assoc]; apply (div_le_iff₀ (by positivity)).mpr; linarith

private theorem step_near_upper {m v : ℕ} (hm : 3 ≤ m) (hvm : v ≤ m) (hmv : m ≤ v + 1) :
    2 * E66Aux20.Rolling.step v ≤ 4 * E66Aux20.Rolling.step m := by
  have hv2 : 2 ≤ (v:ℝ) := by exact_mod_cast (by omega : 2 ≤ v)
  have hvmR : (v:ℝ) ≤ m := by exact_mod_cast hvm
  have hmvR : (m:ℝ) ≤ v+1 := by exact_mod_cast hmv
  have hlog := Real.log_le_log (show 0 < (v:ℝ) by linarith) hvmR
  have hlog' := Real.log_nonneg (show 1 ≤ (v:ℝ) by linarith)
  unfold E66Aux20.Rolling.step
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : (m:ℝ) ≤ 2*v) hlog',
    mul_le_mul_of_nonneg_right hlog (show 0 ≤ (v:ℝ) by linarith)]

/-- Consecutive full bottom-prefix logs differ by at most one factor. -/
theorem logL_succ (H : Rates M) : ∀ᶠ t in atTop,
    s M (M.left t) ≤ s M (M.left (t+1)) ∧
    s M (M.left (t+1)) ≤ (1+4*theta M t) * s M (M.left t) := by
  filter_upwards [widths_evt (H:=H) 3, H.window, inc_window H] with t ht hw hi
  have hlt : M.left t < t := by unfold width at ht; omega
  have ⟨h1,h2⟩ := hw _ (by rfl) hlt
  have h3 := step_near_upper ht h1 h2
  have h4 := (hi _ (le_refl _)).2
  exact ⟨s_mono H (H.mono (Nat.le_succ _)),
    (s_mono H (H.left_step t)).trans (h4.trans (mul_le_mul_of_nonneg_right
      (add_le_add_right h3 1) (pos_s H _).le))⟩

theorem ell_mesh (H : Rates M) : ∀ᶠ t in atTop,
    (1+theta M t/2) * ell M t ≤ ell M (t+1) ∧
    ell M (t+1) ≤ (1+4*theta M t) * ell M t := by
  filter_upwards [logL_succ H, H.increment, theta_small H] with t hl hu ht
  rw [ell_eq H, ell_eq H]
  apply E66Aux20.Rolling.epoch_mesh ht.1 (s_mono H (M.left_le t)) hu.1 _ hl.1 hl.2
  exact hu.2.trans (mul_le_mul_of_nonneg_right (by linarith [ht.1]) (pos_s H _).le)

theorem eta_succ (H : Rates M) : ∀ᶠ t in atTop,
    eta M t / 2 ≤ eta M (t+1) ∧ eta M (t+1) ≤ 2 * eta M t := by
  filter_upwards [ell_mesh H, logL_succ H, theta_small H] with t hm hl ht
  have hle : ell M t ≤ ell M (t+1) := by nlinarith [hm.1, ht.1, ell_pos H t]
  have hcap : ell M (t+1) ≤ 2*ell M t := by nlinarith [hm.2, ht.2, ell_pos H t]
  have hcap' : s M (M.left (t+1)) ≤ 2*s M (M.left t) := by
    nlinarith [hl.2, ht.2, pos_s H (M.left t)]
  change s M (M.left t)/ell M t/2 ≤ s M (M.left (t+1))/ell M (t+1) ∧ _
  constructor
  · rw [div_div]
    apply div_le_div₀ (pos_s H _).le hl.1 (ell_pos H _) ?_
    linarith
  · change s M (M.left (t+1)) / ell M (t+1) ≤ 2 * (s M (M.left t) / ell M t)
    rw [← mul_div_assoc]
    exact div_le_div₀ (mul_nonneg (by norm_num) (pos_s H _).le) hcap' (ell_pos H _) hle
end Erdos66.Roll.Schedule20

namespace Erdos66.Roll.Schedule20
open Filter Topology
open scoped Topology
variable {M : Model}

theorem width_mono (H : Rates M) : Monotone (width M) := by
  apply monotone_nat_of_le_succ
  intro t
  have := H.left_step t
  unfold width
  omega

theorem ell_le_two_s (H : Rates M) (t : ℕ) : ell M t ≤ 2*s M t := by
  rw [ell_eq H]; linarith [s_mono H (M.left_le t)]

theorem within_epoch (H : Rates M) {ε : ℝ} (he : 0 < ε) : ∀ᶠ t in atTop,
    ∀ n, M.N t ≤ n → n < M.N (t+1) →
      ell M t ≤ Real.log n ∧ Real.log n ≤ ell M t + ε*(eta M t * ell M t) := by
  have h4 := (theta_div_eta_zero H).eventually_lt_const (show (0:ℝ)<ε/4 by linarith)
  filter_upwards [h4, ell_mesh H] with t ht hstep n hn hn'
  have hp (t:ℕ) : 0 < M.N t := by
    by_contra! hnot
    have hz : M.N t = 0 := by omega
    have he := ell_pos H t
    simp [ell,hz] at he
  have hL : ell M t ≤ Real.log n := Real.log_le_log (by exact_mod_cast hp t) (by exact_mod_cast hn)
  have hU : Real.log n ≤ ell M (t+1) := Real.log_le_log
    (by exact_mod_cast (hp t).trans_le hn) (by exact_mod_cast hn'.le)
  have hc := (div_lt_iff₀ (eta_pos H t)).mp ht
  constructor
  · exact hL
  · refine hU.trans (hstep.2.trans ?_)
    nlinarith [mul_le_mul_of_nonneg_right hc.le (ell_pos H t).le]

private theorem N_mono (H : Rates M) : Monotone M.N := by
  intro i j hij
  exact Nat.mul_le_mul (U_mono hij) (U_mono (H.mono hij))

/-- Reaching the big summand's lower inactive prefix forces an old count to come from
    at most two window lengths earlier. This bounds the number of remote bins. -/
theorem second_window (H : Rates M) : ∀ᶠ t in atTop,
    M.N (t - 2 * width M t) ≤ M.L t := by
  have hr := ((eta_zero H).comp H.left_inf).eventually_lt_const (show (0:ℝ)<1/4 by norm_num)
  filter_upwards [hr] with t ht
  let v := M.left t
  have hw := width_mono H (M.left_le t)
  have hle : t-2*width M t ≤ M.left v := by
    dsimp [v]; unfold width at hw ⊢; have h := M.left_le t; omega
  have heq := eta_mul_ell H v
  have hU : (M.L t : ℝ) > 0 := by
    have hb := U_mono (M:=M) (Nat.zero_le v)
    exact_mod_cast M.seed_pos.trans_le (by simpa [Model.U, Model.L, v] using hb)
  have hN : (M.N (t-2*width M t):ℝ)>0 := by
    have hh := ell_pos H (t-2*width M t)
    by_contra! h
    have hz : M.N (t-2*width M t)=0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
    simp [ell,hz] at hh
  suffices h : ell M (t-2*width M t) ≤ s M v by
    exact_mod_cast (Real.log_le_log_iff hN hU).mp h
  have h := ell_le_two_s H (t-2*width M t)
  have h' := s_mono H hle
  have he' : s M (M.left v) = eta M v * ell M v := heq.symm
  have ht' : eta M v < 1/4 := ht
  have hu := ell_le_two_s H v
  linarith [mul_le_mul_of_nonneg_right ht'.le (ell_pos H v).le]

theorem loc_midremote_index (H : Rates M) : ∀ᶠ t in atTop,
    ∀ e a, M.L t ≤ a → a < M.N (e+1) → t - 2*width M t ≤ e := by
  filter_upwards [second_window H] with t ht e a ha hae
  by_contra! he
  have hn := N_mono H (show e+1 ≤ t-2*width M t by omega)
  omega

end Erdos66.Roll.Schedule20

namespace Erdos66.Roll.Schedule20
open Filter Topology
open scoped Topology
variable {M : Model}

private theorem N_pos (H : Rates M) (t : ℕ) : 0 < M.N t := by
  have hh := ell_pos H t
  by_contra! h
  simp [ell, Nat.le_zero.mp h] at hh

/-- A genuinely non-neighbor old interval lies below a power-saving of the target `n`.
    The target can be in any epoch after `t`, and no uniformity in the age is lost. -/
theorem prev_gap (H : Rates M) : ∀ᶠ t in atTop, ∀ n a : ℕ,
    M.N (t+1) ≤ n → 0 < a → a ≤ M.N t →
    Real.log a ≤ (1 - theta M t/4) * Real.log n := by
  filter_upwards [theta_small H, ell_mesh H] with t ht hs n a hn ha ha'
  have hla : Real.log a ≤ ell M t := Real.log_le_log
    (by exact_mod_cast ha) (by exact_mod_cast ha')
  have hln : ell M (t+1) ≤ Real.log n := Real.log_le_log
    (by exact_mod_cast N_pos H _) (by exact_mod_cast hn)
  have hth1 : 0 ≤ 1 - theta M t / 4 := by linarith [ht.2]
  have hth2 : 1 ≤ (1 - theta M t / 4) * (1 + theta M t / 2) := by
    nlinarith [mul_nonneg ht.1 (show 0 ≤ 2-theta M t by linarith [ht.2])]
  calc
    _ ≤ ell M t := hla
    _ ≤ ((1-theta M t/4)*(1+theta M t/2)) * ell M t := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hth2 (ell_pos H t).le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hs.1.trans hln) hth1

/-- Any non-tiny partner has logarithmic size at least eta times the center scale. -/
theorem log_lower_of_nontiny (H : Rates M) {t a : ℕ} (ha : M.L t ≤ a) :
    eta M t * ell M t ≤ Real.log a := by
  rw [eta_mul_ell H]; apply Real.log_le_log _ (by exact_mod_cast ha)
  have hh := U_mono (M:=M) (Nat.zero_le (M.left t))
  exact_mod_cast M.seed_pos.trans_le (by simpa [Model.U, Model.L] using hh)

end Erdos66.Roll.Schedule20
#print axioms Erdos66.Roll.Schedule20.second_window
#print axioms Erdos66.Roll.Schedule20.within_epoch
#print axioms Erdos66.Roll.Schedule20.prev_gap

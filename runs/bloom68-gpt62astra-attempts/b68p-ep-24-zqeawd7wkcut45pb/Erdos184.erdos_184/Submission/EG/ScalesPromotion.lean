import Submission.EG.ScalesBasic

/-! # Numerical bounds at the stopping test

`radius s P j` uses natural powers, exactly as in `Cores.scale`.  The growth
certificate at a stop, **not** a bound assumed on the number of rounds, pays
for the increase in the exponent. The results allow `P = 102` or `P = 104`
when `K = 100`.
-/

namespace EG.Scales
open Filter Real
noncomputable section

def stageExp (s : ℝ) (P j : ℕ) : ℝ := (P : ℝ)^j * ε s

def radius (s : ℝ) (P j : ℕ) : ℝ := (r₀ s)^(P^j)

theorem stageExp_succ (s : ℝ) (P j : ℕ) : stageExp s P (j+1) = (P : ℝ) * stageExp s P j := by
  rw [stageExp, stageExp, pow_succ]; ring

theorem radius_succ (s : ℝ) (P j : ℕ) : radius s P (j+1) = (radius s P j)^P := by
  simp only [radius, pow_succ P j, pow_mul]

theorem radius_eq {s : ℝ} (hs : 0 ≤ s) (P j : ℕ) : radius s P j = s ^ stageExp s P j := by
  simpa [stageExp, radius, r₀, mul_comm (ε s)] using (rpow_mul_natCast hs (ε s) (P^j)).symm

theorem radius_ge_initial {s : ℝ} (hs : 1 ≤ r₀ s) {P : ℕ} (hP : 0 < P) (j : ℕ) :
    r₀ s ≤ radius s P j := by
  simpa only [radius, pow_one] using pow_le_pow_right₀ hs (Nat.one_le_pow j P hP)

/-- Eighth-power form of the geometric growth certificate (`M=P^8` suffices). -/
theorem power_growth {P M k₀ s : ℝ} {j : ℕ} (hk : 0 ≤ k₀)
    (hM : P^8 ≤ 1+M) (hg : (1+M)^j * k₀ ≤ s) : (P^j)^8 * k₀ ≤ s := by
  calc _ = (P^8)^j * k₀ := by rw [← pow_mul, Nat.mul_comm, pow_mul]
       _ ≤ _ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hM j) hk).trans hg

/-- The small-union threshold and the growth certificate imply `P^j ≤ √y`.
No integer rounding or real logarithm of the round count is needed. -/
theorem le_sqrt_of_growth {s k₀ z : ℝ} (hs : 0 < s) (hy : 0 < y s)
    (hk : s / (y s)^4 ≤ k₀) (hg : z^8 * k₀ ≤ s) : z ≤ √(y s) := by
  have h := (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ z^8)).trans hg
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  have hz : z^8 ≤ (y s)^4 := (mul_le_mul_iff_right₀ hs).mp (by linarith only [h])
  apply le_sqrt_of_sq_le
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) hy.le
  simpa only [← pow_mul] using hz

theorem stageExp_le {s k₀ : ℝ} {P j : ℕ} (hs : 0 < s) (hy : 0 < y s)
    (hk : s / (y s)^4 ≤ k₀) (hg : ((P : ℝ)^j)^8 * k₀ ≤ s) :
    stageExp s P j ≤ (y s)^(-(3/2 : ℝ)) := by
  calc stageExp s P j ≤ √(y s) / (y s)^2 := by
         unfold stageExp ε
         rw [← div_eq_mul_one_div]
         gcongr
         exact le_sqrt_of_growth hs hy hk hg
       _ = _ := by
         rw [sqrt_eq_rpow, ← rpow_natCast (y s) 2, ← rpow_sub hy]
         norm_num

/-- Fixed-exponent cleanup on the initial cores is legitimate eventually. -/
theorem eventually_initial_expansion {u : ℝ} (hu : u < 1) :
    ∀ᶠ s : ℝ in atTop, s ^ u ≤ s / r₀ s := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_ε.eventually_lt_const (by linarith : 0 < 1-u)]
    with s hs he
  calc s^u ≤ s^(1 - ε s) := rpow_le_rpow_of_exponent_le hs.le (by linarith)
       _ = s / r₀ s := by rw [rpow_sub (by linarith : 0 < s), rpow_one, r₀]

/-- A fixed fraction of the supply survives the lift. The extra exponent in
`P ≥ K+2` absorbs the constant loss from the subsequent enlargement. -/
theorem cleanup_allowance {r s c₁ : ℝ} {K P : ℕ} (hs : 0 < s) (hr : 1 ≤ r)
    (hc : 0 < c₁) (hloss : 2 ≤ c₁*r) (hP : K+2 ≤ P) :
    s / r^P ≤ (c₁*s/r) * (s/r^K) / (2*s) := by
  have hrp : 0 < r := by linarith
  have hden : 2*r^(K+1) ≤ c₁*r^P := calc
    _ ≤ (c₁*r)*r^(K+1) := by gcongr
    _ = c₁*r^(K+2) := by rw [pow_succ r (K+1)]; ring
    _ ≤ _ := by gcongr
  calc s/r^P ≤ c₁*s / (2*r^(K+1)) := by
         apply (div_le_div_iff₀ (by positivity) (by positivity)).2
         linarith only [mul_le_mul_of_nonneg_left hden hs.le]
       _ = _ := by rw [pow_succ]; field_simp

/-- LC's `c₀ s/r²` proxies and local pieces are at most half the retired order. -/
theorem proxy_allowance {s r c₀ k : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (hc : 2*c₀ ≤ r) (hk : s/r ≤ k) : c₀*s/r^2 ≤ k/2 := by
  apply le_trans _ (b := (s/r)/2) (by gcongr)
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hs hr.le)]

/-- All bounds needed at a reached test. The expansion bound has the actual
post-lift enlargement expression, in ambient rather than retired order. -/
structure StopBounds (s : ℝ) (K P j : ℕ) (rStar c₀ c₁ : ℝ) : Prop where
  exponent : stageExp s P j ≤ (y s)^(-(3/2 : ℝ))
  next_small : (P : ℝ) * stageExp s P j < 1/1000
  initial_le : r₀ s ≤ radius s P j
  lc_lower : rStar ≤ radius s P j
  lc_upper : radius s P j ≤ s^(1/1000 : ℝ)
  proxy : ∀ k : ℝ, s / radius s P j ≤ k → c₀*s/(radius s P j)^2 ≤ k/2
  expansion : s ^ (999/1000 : ℝ) ≤
    (c₁*s / radius s P j) * (s / (radius s P j)^K) / (2*s)
  supply_range : 0 ≤ c₁*s / radius s P j ∧ c₁*s / radius s P j ≤ s/2
  contact_range : 0 ≤ s / (radius s P j)^K ∧ s / (radius s P j)^K ≤ s

/-- One cutoff works for **every** stopping index and initial core mass at
this order. Feed in `Stopped.power_growth` (or `power_growth` above). -/
theorem eventually_stop_bounds (K P : ℕ) (hP : K+2 ≤ P) (rStar c₀ c₁ : ℝ) (hc : 0 < c₁) :
    ∀ᶠ s : ℝ in atTop, ∀ (j : ℕ) (k₀ : ℝ), s / (y s)^4 ≤ k₀ →
      ((P : ℝ)^j)^8 * k₀ ≤ s → StopBounds s K P j rStar c₀ c₁ := by
  have hlim : Tendsto (fun s => (P : ℝ) * (y s)^(-(3/2 : ℝ))) atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3/2)).comp tendsto_y).const_mul (P : ℝ)
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_y.eventually_gt_atTop 0,
    tendsto_r₀.eventually_ge_atTop 1, tendsto_r₀.eventually_ge_atTop rStar,
    tendsto_r₀.eventually_ge_atTop (2*c₀), tendsto_r₀.eventually_ge_atTop (2/c₁),
    tendsto_r₀.eventually_ge_atTop (2*c₁),
    hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1/1000)] with s hs hy hr₀ hstar hc₀ hc₁ hsup he
  intro j k₀ hk hg
  have hsp : 0 < s := by linarith
  have hr := radius_ge_initial hr₀ (by omega : 0 < P) j
  have hr1 := hr₀.trans hr
  have hrp : 0 < radius s P j := zero_lt_one.trans_le hr1
  have hp1 : 1 ≤ (P : ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
  have hnext := (mul_le_mul_of_nonneg_left (stageExp_le hsp hy hk hg) (Nat.cast_nonneg P)).trans_lt he
  have hse : stageExp s P j ≤ (P : ℝ)*stageExp s P j :=
    le_mul_of_one_le_left (mul_nonneg (by positivity) (ε_pos hy).le) hp1
  refine ⟨stageExp_le hsp hy hk hg, hnext, hr, hstar.trans hr, ?_, ?_, ?_, ?_, ?_⟩
  · rw [radius_eq hsp.le]
    exact rpow_le_rpow_of_exponent_le hs.le (hse.trans hnext.le)
  · exact fun _ hk' => proxy_allowance hsp.le (by linarith) (hc₀.trans hr) hk'
  · apply le_trans _ (cleanup_allowance hsp hr1 hc (by
      simpa only [mul_comm] using (div_le_iff₀ hc).mp (hc₁.trans hr)) hP)
    calc s ^ (999/1000 : ℝ) ≤ s ^ (1 - stageExp s P j * P) :=
           rpow_le_rpow_of_exponent_le hs.le (by linarith)
         _ = _ := by rw [rpow_sub hsp, rpow_one, rpow_mul_natCast hsp.le, radius_eq hsp.le]

  · refine ⟨by positivity, (div_le_div_iff₀ hrp zero_lt_two).mpr ?_⟩
    linarith only [mul_le_mul_of_nonneg_right (hsup.trans hr) hsp.le]
  · exact ⟨by positivity, div_le_self hsp.le (one_le_pow₀ hr1)⟩

end
end EG.Scales

import Submission.RollRemoteMargin20

/-! # Downstream power bounds for the rolling convolution estimates -/

namespace Erdos66.Roll.Schedule20
open Filter Topology
open scoped Topology
variable {M : Model}

theorem ell_succ_small_logL (H : Rates M) : ∀ᶠ t in atTop,
    ell M (t+1) - ell M t ≤ Real.log (M.L t)/4 := by
  have hr := (theta_div_eta_zero H).eventually_lt_const (show (0:ℝ)<1/16 by norm_num)
  filter_upwards [hr,ell_mesh H] with t hh h
  have hb := (div_lt_iff₀ (eta_pos H t)).mp hh
  rw [← eta_mul_ell H]
  nlinarith [mul_le_mul_of_nonneg_right hb.le (ell_pos H t).le,h.2]

private theorem monoRadPos (c : ℕ) : 0 < M.rad c := by
  have h1 := (M.prime_p c).pos
  have h2 := M.b_pos c
  unfold Model.rad
  positivity

private theorem U_pos' (c : ℕ) : 0 < M.U c := by
  induction c with
  | zero => exact M.seed_pos
  | succ i ih => exact mul_pos ih (monoRadPos _)

private theorem theta_older {t c} (h3 : 3 ≤ width M t) (h1 : width M c ≤ width M t)
    (h2 : width M t ≤ width M c+1) : theta M c ≤ 2*theta M t := by
  have hcR : 2 ≤ (width M c:ℝ) := by exact_mod_cast (by omega : 2 ≤ width M c)
  have htR : 3 ≤ (width M t:ℝ) := by exact_mod_cast h3
  have h2R : (width M t:ℝ) ≤ width M c+1 := by exact_mod_cast h2
  have hlog : Real.log (width M c) ≤ Real.log (width M t) := Real.log_le_log
    (show 0 < (width M c:ℝ) by linarith) (by exact_mod_cast h1)
  have hlogP := Real.log_nonneg (show 1 ≤ (width M c:ℝ) by linarith)
  unfold theta E66Aux20.Rolling.step
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left (show (width M t:ℝ) ≤ 2*width M c by linarith) hlogP,
    mul_le_mul_of_nonneg_right hlog (show 0 ≤ (width M c:ℝ) by linarith)]

theorem rad_sq_le_L (H : Rates M) : ∀ᶠ t in atTop, ∀ c ∈ M.wall t,
    (M.rad c)^2 ≤ M.L t := by
  obtain ⟨C,hC⟩ := eventually_atTop.mp H.increment
  have heps := (theta_div_eta_zero H).eventually_lt_const (show (0:ℝ)<1/8 by norm_num)
  filter_upwards [tendsto_atTop.mp H.left_inf C,tendsto_atTop.mp H.width_inf 3,H.window,
    heps,theta_small H] with t ht h3 hw he hth c hc
  have hwall : M.left t ≤ c ∧ c < t := Finset.mem_Ico.mp hc
  have hRat := (hC _ (ht.trans hwall.1)).2
  obtain ⟨h1,h2⟩ := hw _ hwall.1 hwall.2
  have hθ := theta_older h3 h1 h2
  have hS := s_mono H hwall.2.le
  have hposU (k : ℕ) : 0 < (M.U k :ℝ) := by exact_mod_cast U_pos' (M:=M) k
  have hposR : 0 < (M.rad c:ℝ) := by exact_mod_cast monoRadPos (M:=M) c
  have hh : s M (c+1) = s M c + Real.log (M.rad c) := by
    rw [s, Model.U, Nat.cast_mul, Real.log_mul (hposU _).ne' hposR.ne']; rfl
  rw [hh] at hRat
  have hSpos : 0 ≤ s M c := Real.log_nonneg (by exact_mod_cast (U_pos' (M:=M) c : 1 ≤ M.U c))
  have hT : s M t ≤ ell M t := by
    rw [ell_eq H]
    have hb : (0:ℝ) ≤ s M (M.left t) := Real.log_nonneg (by exact_mod_cast (U_pos' _ : 1 ≤ M.U (M.left t)))
    linarith
  have hlog : 2 * Real.log (M.rad c) ≤ eta M t * ell M t := by
    have hy := (div_lt_iff₀ (eta_pos H t)).mp he
    nlinarith [mul_le_mul_of_nonneg_right hθ hSpos,
      mul_le_mul_of_nonneg_left (hS.trans hT) hth.1,
      mul_le_mul_of_nonneg_right hy.le (ell_pos H t).le]
  rw [eta_mul_ell H] at hlog
  have hh' : Real.log ((M.rad c:ℝ)^2) ≤ Real.log (M.L t) := by simpa [Real.log_pow] using hlog
  exact_mod_cast (Real.log_le_log_iff (sq_pos_of_pos hposR) (hposU _)).mp hh'

private theorem lower_pow (d : ℕ) {a : ℝ} (h : (-1:ℝ) ≤ a) (hd : 1 ≤ d) : (d:ℝ)⁻¹ ≤ (d:ℝ)^a := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) h

theorem midremote_linear (H : Rates M) : ∀ᶠ t in atTop, ∀ r s' : ℕ,
    r ≤ t → s' ≤ t → t ≤ s' + 1 → M.L s' < M.N (r+1) →
    ell M t/(16*(width M t)) ≤ Real.log (M.L r) := by
  filter_upwards [midremote_margin_floor H,tendsto_atTop.mp H.width_inf 1]
    with t hm hd r s' hrt hs hts hr
  have he := (hm r s' hrt hs hts hr).2.2.2
  have hx := lower_pow _ (show (-1:ℝ) ≤ -(1/4) by norm_num) hd
  rw [← eta_mul_ell H]
  calc
    _ = (width M t:ℝ)⁻¹ * ell M t/16 := by ring
    _ ≤ _ := le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx (ell_pos H t).le) (by norm_num)) he

end Erdos66.Roll.Schedule20

namespace Erdos66.Roll.Schedule20
open Filter Topology
open scoped Topology
variable {M : Model}

/-- Common precise lower bound on the cutoff's logarithm and on the gap to previous epoch. -/
theorem remote_gap_lower (H : Rates M) : ∀ᶠ t in atTop, ∀ s', t ≤ s' → s' ≤ t+1 →
    ell M (t+1) / (256 * ((width M (t+1):ℝ) + 2)^2) ≤ ell M (t+1)-ell M t ∧
    ell M (t+1) / (256 * ((width M (t+1):ℝ) + 2)^2) ≤ Real.log (M.L s') := by
  filter_upwards [ell_mesh H, theta_small H, tendsto_atTop.mp H.width_inf 4, eta_bounds H]
    with t hm ht h4 he s' hs hs'
  have hd4 : (4:ℝ) ≤ width M t := by exact_mod_cast h4
  have hlog4 := Real.log_le_log (show (0:ℝ)<4 by norm_num) hd4
  have hbig : (1:ℝ) ≤ Real.log (width M t) := by
    have hh : Real.log 4 = 2*Real.log 2 := by
      rw [← show (2:ℝ)^2 = 4 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hd0 : 0 < (width M t:ℝ) := by positivity
  have hθ : 1 / (32*(width M t)) ≤ theta M t := by
    unfold theta E66Aux20.Rolling.step; gcongr
  have h2 : ell M (t+1) ≤ 2*ell M t := by
    nlinarith [ht.2,hm.2,ell_pos H t]
  have hLL : Real.log (M.L t) ≤ Real.log (M.L s') := s_mono H (H.mono hs)
  have hden : (128:ℝ) * width M t ≤ 256 * ((width M (t+1):ℝ)+2)^2 := by
    have hww : (width M t:ℝ) ≤ width M (t+1) := by exact_mod_cast width_mono H (Nat.le_succ t)
    nlinarith [sq_nonneg ((width M (t+1):ℝ))]
  have hsmall : ell M (t+1) / (256 * ((width M (t+1):ℝ)+2)^2) ≤
       ell M t / (64*width M t) := by
    calc
      _ ≤ ell M (t+1)/(128*width M t) :=
        div_le_div_of_nonneg_left (ell_pos H _).le (by positivity) hden
      _ ≤ (2*ell M t)/(128*width M t) := div_le_div_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  apply And.intro (hsmall.trans ?_) (hsmall.trans ?_)
  · have hh := mul_le_mul_of_nonneg_right hθ (ell_pos H t).le
    calc
      _ = (1/(32*width M t)) * ell M t/2 := by ring
      _ ≤ _ := by linarith [hm.1]
  · have hi : 1 ≤ width M t := by omega
    have hR := (div_le_div_of_nonneg_right (lower_pow _ (show (-1:ℝ) ≤ -(1/8) by norm_num) hi) (by norm_num : (0:ℝ) ≤ 2)).trans he.1
    have hett := mul_le_mul_of_nonneg_right hR (ell_pos H t).le
    rw [eta_mul_ell H] at hett
    apply le_trans _ hLL
    have pp : 0 ≤ (width M t:ℝ)⁻¹*ell M t := mul_nonneg (inv_nonneg.mpr hd0.le) (ell_pos H t).le
    calc
      _ = (width M t:ℝ)⁻¹ * ell M t / 64 := by ring
      _ ≤ _ := by linarith

end Erdos66.Roll.Schedule20
#print axioms Erdos66.Roll.Schedule20.remote_gap_lower

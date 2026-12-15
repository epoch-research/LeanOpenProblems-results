import Submission.Base
import Submission.HarmLawDickman

/-!
Relate the pair of harmonic weights to the shifted Dickman function.
First identify their sum, by uniqueness for the scalar equation it satisfies.
Then integrate an identity for `(f-D)/x` to obtain a moving integral with
positive kernel; transfer this identity to `g` using the sum formula.
-/

set_option autoImplicit false

noncomputable section
namespace E970.Harm.LawAux
open Set

variable {x : ℝ}

private lemma shift_cont : Continuous (fun t : ℝ => t - 1) :=
  continuous_id'.sub continuous_const

/-! ### Formula for the sum -/

private lemma sum_first (hx : 2 ≤ x) (hx3 : x ≤ 3) :
    f x + g x = D x + x / (x-1) * D (x-1) := by
  -- `g` and the delayed `D` are constant here, giving `f = D + 1/(x-1)`.
  have h : f x - D x - 1 / (x-1) = 0 := by
    apply zero_on_interval (fun t => f t - D t - 1 / (t-1)) hx
    · have hi : ContinuousOn (fun t => 1 / (t-1)) (Icc 2 x) :=
        continuousOn_const.div shift_cont.continuousOn (fun t ht => by linarith [ht.1])
      exact (f_cont.sub D_cont).continuousOn.sub hi
    · rw [f_init le_rfl, D_init le_rfl]; norm_num
    · intro t ht htx
      have hn : t - 1 ≠ 0 := by linarith
      apply (((f_deriv ht).fun_sub (D_deriv ht)).fun_sub
        ((hasDerivAt_const t (1 : ℝ)).fun_div ((hasDerivAt_id' t).sub_const 1) hn)).congr_deriv
      rw [g_init (by linarith), D_init (by linarith)]
      field_simp
      ring
  have hf : f x = 1 / (x-1) + D x := sub_eq_iff_eq_add.mp (sub_eq_zero.mp h)
  rw [hf, g_init hx3, D_init (show x-1 ≤ 2 by linarith)]
  have hn : x-1 ≠ 0 := by linarith
  field_simp
  ring

private lemma sum_step (hx : 3 ≤ x)
    (hprev : ∀ y : ℝ, 2 ≤ y → y ≤ x-1 →
      f y + g y = D y + y / (y-1) * D (y-1)) :
    f x + g x = D x + x / (x-1) * D (x-1) := by
  apply sub_eq_zero.mp
  apply zero_on_interval (fun t => f t + g t - (D t + t / (t-1) * D (t-1))) hx
  · have hd : ContinuousOn (fun t => t / (t-1)) (Icc 3 x) :=
      (continuousOn_id' _).div shift_cont.continuousOn (fun t ht => by linarith [ht.1])
    exact (f_cont.add g_cont).continuousOn.sub (D_cont.continuousOn.add
      (hd.mul (D_cont.comp shift_cont).continuousOn))
  · exact sub_eq_zero.mpr (sum_first (by norm_num) le_rfl)
  · intro t ht htx
    have ht2 : 2 < t := by linarith
    have hn : t - 1 ≠ 0 := by linarith
    have hn' : t - 1 - 1 ≠ 0 := by linarith
    have hdr := (hasDerivAt_id' t).fun_div ((hasDerivAt_id' t).sub_const 1) hn
    have hshift := (D_deriv (show 2 < t-1 by linarith)).comp_sub_const t 1
    apply (((f_deriv ht2).fun_add (g_deriv ht)).fun_sub
      ((D_deriv ht2).fun_add (hdr.fun_mul hshift))).congr_deriv
    -- The difference of derivatives vanishes by the identity one unit earlier.
    rw [eq_sub_of_add_eq (hprev (t-1) (by linarith) (by linarith))]
    field_simp
    ring

lemma fg_sum (hx : 2 ≤ x) : f x + g x = D x + x / (x-1) * D (x-1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  induction n generalizing x with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    rcases le_total x 3 with h|h
    · exact sum_first hx h
    apply sum_step h
    intro y hy hyx
    apply ih hy
    push_cast at hn
    linarith

/-! ### Positive integral formulas -/

/-- The weight `h(v)/v²`, with a continuous extension of the denominator. -/
def scaled (h : ℝ → ℝ) (v : ℝ) := h v / den v ^ 2

lemma scaled_cont {h : ℝ → ℝ} (hh : Continuous h) : Continuous (scaled h) :=
  hh.div (den_cont.pow 2) (fun v => pow_ne_zero _ (den_pos v).ne')

lemma scaled_eq (h : ℝ → ℝ) (hx : 1 ≤ x) : scaled h x = h x / x^2 := by
  rw [scaled, den_eq hx]

private lemma window_g_two : window (scaled g) 2 = 1/2 := by
  -- On [1,2] the integrand is just `1/v²`.
  have hi : (∫ v in (1 : ℝ)..2, scaled g v) + 1 / 2 - 1 = 0 := by
    apply zero_on_interval (fun t => (∫ v in (1 : ℝ)..t, scaled g v) + 1 / t - 1)
      (show (1 : ℝ) ≤ 2 by norm_num)
    · have hc : ContinuousOn (fun t => 1 / t) (Icc (1:ℝ) 2) :=
        continuousOn_const.div (continuousOn_id' _) (fun t ht => by linarith [ht.1])
      exact ((primitive_cont (scaled_cont g_cont) 1).continuousOn.add hc).sub continuousOn_const
    · simp
    · intro t ht ht2
      have hn : t ≠ 0 := by linarith
      apply (((primitive_deriv (scaled_cont g_cont) 1 t).fun_add
        ((hasDerivAt_const t (1 : ℝ)).fun_div (hasDerivAt_id' t) hn)).sub_const 1).congr_deriv
      rw [scaled_eq g ht.le, g_init (by linarith)]
      ring
  unfold window
  rw [show (2 : ℝ) - 1 = 1 by norm_num]
  linarith

/-- The derivative of `(f-D)/x` is the difference of the values of `g(v)/v²`
at the endpoints of the moving interval. -/
lemma f_window (hx : 2 ≤ x) : (f x - D x) / x = window (scaled g) x := by
  apply sub_eq_zero.mp
  apply zero_on_interval (fun t => (f t - D t) / t - window (scaled g) t) hx
  · have hc : ContinuousOn (fun t => (f t - D t) / t) (Icc 2 x) :=
      (f_cont.sub D_cont).continuousOn.div (continuousOn_id' _) (fun t ht => by linarith [ht.1])
    exact hc.sub (window_cont (scaled_cont g_cont)).continuousOn
  · rw [window_g_two, f_init le_rfl, D_init le_rfl]; norm_num
  · intro t ht _
    have hn : t ≠ 0 := by linarith
    have hn' : t - 1 ≠ 0 := by linarith
    apply ((((f_deriv ht).fun_sub (D_deriv ht)).fun_div (hasDerivAt_id' t) hn).fun_sub
      (window_deriv (scaled_cont g_cont) t)).congr_deriv
    rw [scaled_eq g (show 1 ≤ t by linarith), scaled_eq g (show 1 ≤ t-1 by linarith),
      eq_sub_of_add_eq (fg_sum ht.le)]
    field_simp
    ring

/-- Integrate `(f(t)/t)' = -f(t)/t² - g(t-1)/(t-1)²` over a unit interval.
This also handles the initial value of the `g` identity at 3. -/
private lemma f_balance (hx : 3 ≤ x) :
    f x / x + window (scaled f) x + window (scaled g) (x-1) = f (x-1) / (x-1) := by
  apply sub_eq_zero.mp
  apply zero_on_interval (fun t => f t / t + (∫ v in (x-1)..t, scaled f v) +
    (∫ v in (x-1-1)..(t-1), scaled g v) - f (x-1) / (x-1)) (show x-1 ≤ x by linarith)
  · have hc : ContinuousOn (fun t => f t / t) (Icc (x-1) x) :=
      f_cont.continuousOn.div (continuousOn_id' _) (fun t ht => by linarith [ht.1])
    exact ((hc.add (primitive_cont (scaled_cont f_cont) (x-1)).continuousOn).add
       ((primitive_cont (scaled_cont g_cont) (x-1-1)).comp shift_cont).continuousOn).sub
       continuousOn_const
  · simp
  · intro t ht _
    have ht2 : 2 < t := by linarith
    have hn : t ≠ 0 := by linarith
    apply (((((f_deriv ht2).fun_div (hasDerivAt_id' t) hn).fun_add
      (primitive_deriv (scaled_cont f_cont) (x-1) t)).fun_add
      ((primitive_deriv (scaled_cont g_cont) (x-1-1) (t-1)).comp_sub_const t 1)).sub_const
      (f (x-1) / (x-1))).congr_deriv
    rw [scaled_eq f (by linarith), scaled_eq g (by linarith)]
    field_simp
    ring

lemma g_window (hx : 3 ≤ x) : (g x - D x) / x = window (scaled f) x := by
  have hb := f_balance hx
  rw [← f_window (show 2 ≤ x - 1 by linarith), sub_div] at hb
  have hg : g x = D x + x / (x-1) * D (x-1) - f x := by
    linarith [fg_sum (show 2 ≤ x by linarith)]
  have hn : x ≠ 0 := by linarith
  calc
    (g x - D x) / x = D (x-1) / (x-1) - f x / x := by
      rw [hg]; field_simp; ring
    _ = window (scaled f) x := by linarith

/-! ### Positivity of both weights by ruling out a first zero of their minimum -/

lemma fg_pos (hx : 1 ≤ x) : 0 < f x ∧ 0 < g x := by
  apply lt_min_iff.mp
  have h0 : 0 < min (f 1) (g 1) := by
    rw [f_init (by norm_num), g_init (by norm_num)]; norm_num
  apply stays_pos (f_cont.min g_cont) h0 _ hx
  intro t ht _ hnn
  apply lt_min
  · rcases le_total t 2 with h|h
    · rw [f_init h]; norm_num
    have hp : 0 ≤ (f t - D t) / t := by
      rw [f_window h]
      apply intervalIntegral.integral_nonneg (show t-1 ≤ t by linarith)
      intro v hv
      have hv' : v ∈ Icc 1 t := ⟨by linarith [hv.1], hv.2⟩
      exact div_nonneg (le_min_iff.mp (hnn v hv')).2 (sq_nonneg _)
    have := (le_div_iff₀ (show 0 < t by linarith)).mp hp
    linarith [D_pos t]
  · rcases le_total t 3 with h|h
    · rw [g_init h]; norm_num
    have hp : 0 ≤ (g t - D t) / t := by
      rw [g_window h]
      apply intervalIntegral.integral_nonneg (show t-1 ≤ t by linarith)
      intro v hv
      have hv' : v ∈ Icc 1 t := ⟨by linarith [hv.1], hv.2⟩
      exact div_nonneg (le_min_iff.mp (hnn v hv')).1 (sq_nonneg _)
    have := (le_div_iff₀ (show 0 < t by linarith)).mp hp
    linarith [D_pos t]

lemma f_antitone : Antitone f := by
  rw [f_eq]
  apply delay_antitone (kernel_cont g_cont)
  intro v hv
  exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (fg_pos hv).2.le

lemma g_antitone : Antitone g := by
  rw [g_eq]
  apply delay_antitone (kernel_cont f_cont)
  intro v hv
  exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _))
    (fg_pos (show 1 ≤ v by linarith)).1.le

end E970.Harm.LawAux

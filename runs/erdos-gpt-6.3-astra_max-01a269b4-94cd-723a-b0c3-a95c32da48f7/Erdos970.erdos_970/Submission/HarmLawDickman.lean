import Submission.Base
import Submission.HarmLawDelay

/-!
The auxiliary function `D` is the Dickman function shifted to start decaying
at 2. The key point is that its delayed differential equation gives a positive
integral equation as well. This yields arbitrarily high powers of decay by
iteration, without requiring asymptotics for the Dickman function.
-/

set_option autoImplicit false

noncomputable section
namespace E970.Harm.LawAux
open Set

variable {a b x : ℝ} {H : ℝ → ℝ}

/-! ### Moving integrals and two elementary principles for continuous functions -/

def window (H : ℝ → ℝ) (x : ℝ) := ∫ v in (x-1)..x, H v

lemma window_split (hH : Continuous H) (a : ℝ) : window H =
    fun x => (∫ v in a..x, H v) - ∫ v in a..(x-1), H v := by
  funext x
  exact (intervalIntegral.integral_interval_sub_left (hH.intervalIntegrable a x)
    (hH.intervalIntegrable a (x-1))).symm

lemma window_cont (hH : Continuous H) : Continuous (window H) := by
  rw [window_split hH 0]
  exact (primitive_cont hH 0).sub ((primitive_cont hH 0).comp
    (continuous_id'.sub continuous_const))

lemma window_deriv (hH : Continuous H) (x : ℝ) :
    HasDerivAt (window H) (H x - H (x-1)) x := by
  rw [window_split hH 0]
  exact (primitive_deriv hH 0 x).fun_sub ((primitive_deriv hH 0 (x-1)).comp_sub_const x 1)

/-- We only require the derivative in the interior, so this applies right
up to the breakpoints in the method of steps. -/
lemma zero_on_interval (F : ℝ → ℝ) (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (ha : F a = 0) (hd : ∀ t, a < t → t < b → HasDerivAt F 0 t) : F b = 0 := by
  rcases hab.eq_or_lt with h|h
  · exact h ▸ ha
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) h hc
    (fun t ht => hd t ht.1 ht.2)
  have hz := (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr h.ne')
  exact (sub_eq_zero.mp hz).trans ha

/-- A first zero argument. If there is a first point where positivity fails,
we still have nonnegativity on the *closed* interval up to that point. -/
lemma stays_pos (hc : Continuous H) (ha : 0 < H a)
    (step : ∀ t, a < t → (∀ v ∈ Ico a t, 0 < H v) →
      (∀ v ∈ Icc a t, 0 ≤ H v) → 0 < H t) (hx : a ≤ x) : 0 < H x := by
  by_contra! hn
  let S := Ici a ∩ {t | H t ≤ 0}
  have hs : IsClosed S := isClosed_Ici.inter (isClosed_le hc continuous_const)
  have hmin : IsLeast S (sInf S) := hs.isLeast_csInf ⟨x, hx, hn⟩
    ⟨a, fun _ hv => hv.1⟩
  have hlt : a < sInf S := lt_of_le_of_ne hmin.1.1 (by
    intro h
    exact ha.not_ge ((congrArg H h).trans_le hmin.1.2))
  have hp : ∀ v ∈ Ico a (sInf S), 0 < H v := by
    intro v hv
    exact lt_of_not_ge fun h => hv.2.not_ge (hmin.2 ⟨hv.1, h⟩)
  apply (step (sInf S) hlt hp ?_).not_ge hmin.1.2
  rw [← closure_Ico hlt.ne]
  exact fun _ hv => le_on_closure (fun v h => (hp v h).le)
    continuousOn_const hc.continuousOn hv

/-! ### Positivity and monotonicity -/

private lemma D_window_two : window D 2 = 1 := by
  unfold window
  have he : EqOn D (fun _ => (1 : ℝ)) (uIcc (2-1) 2) := by
    rw [uIcc_of_le (by norm_num)]
    exact fun v hv => D_init hv.2
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- Integrate the equation for D once to remove the minus sign. -/
lemma D_window (hx : 2 ≤ x) : (x-1) * D x = window D x := by
  apply sub_eq_zero.mp
  apply zero_on_interval (fun t => (t-1) * D t - window D t) hx
  · exact (((continuous_id'.sub continuous_const).mul D_cont).sub
      (window_cont D_cont)).continuousOn
  · rw [D_init le_rfl, D_window_two]; norm_num
  · intro t ht _
    have hn : t - 1 ≠ 0 := by linarith
    apply ((((hasDerivAt_id' t).sub_const 1).fun_mul (D_deriv ht)).fun_sub
      (window_deriv D_cont t)).congr_deriv
    field_simp
    ring

lemma D_pos (x : ℝ) : 0 < D x := by
  rcases le_total x 1 with hx|hx
  · rw [D_init (by linarith)]; norm_num
  apply stays_pos D_cont (show 0 < D 1 by rw [D_init (by norm_num)]; norm_num) _ hx
  intro t _ hpos hnn
  rcases le_total t 2 with ht|ht
  · rw [D_init ht]; norm_num
  have hp : 0 < window D t := by
    apply intervalIntegral.integral_pos (by linarith : t-1 < t) D_cont.continuousOn
    · intro v hv
      exact hnn v ⟨by linarith [hv.1], hv.2⟩
    · exact ⟨t-1, ⟨le_rfl, by linarith⟩, hpos (t-1) ⟨by linarith, by linarith⟩⟩
  rw [← D_window ht] at hp
  exact pos_of_mul_pos_right hp (by linarith)

lemma D_antitone : Antitone D := by
  rw [D_eq]
  apply delay_antitone (back_cont D_cont)
  exact fun v _ => (div_pos (D_pos v) (den_pos v)).le

/-! ### Power bounds -/

/-- A factor `1/(x-1)` is gained at each step. -/
lemma D_step (hx : 2 ≤ x) : D x ≤ D (x-1) / (x-1) := by
  rw [le_div_iff₀ (by linarith : 0 < x - 1), mul_comm, D_window hx]
  calc
    window D x ≤ ∫ _ in (x-1)..x, D (x-1) :=
      intervalIntegral.integral_mono_on (by linarith : x-1 ≤ x)
        (D_cont.intervalIntegrable _ _) intervalIntegrable_const
        (fun v hv => D_antitone hv.1)
    _ = D (x-1) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

lemma shift_bound {C : ℝ} (hc : 0 ≤ C) (hx : 2 ≤ x) (k : ℕ) :
    C / (x-1)^k ≤ (C * 2^k) / x^k := by
  have h1 : 0 < x - 1 := by linarith
  have h2 : 0 < x := by linarith
  rw [div_le_div_iff₀ (pow_pos h1 _) (pow_pos h2 _), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2.le (by linarith) _) hc

lemma D_decay (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → D x ≤ C / x^k := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, fun x hx => ?_⟩
    simpa only [D_init (show (1 : ℝ) ≤ 2 by norm_num), pow_zero, div_one] using
      (show D x ≤ D 1 from D_antitone hx)
  | succ k ih =>
    obtain ⟨C, hc, hD⟩ := ih
    refine ⟨C * 2^(k+1), one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (by norm_num)), ?_⟩
    intro x hx
    have hpos : 0 < x := by linarith
    rcases le_total x 2 with h|h
    · rw [D_init h, le_div_iff₀ (pow_pos hpos _), one_mul]
      exact (pow_le_pow_left₀ hpos.le h (k+1)).trans (le_mul_of_one_le_left (by positivity) hc)
    calc
      D x ≤ D (x-1) / (x-1) := D_step h
      _ ≤ C / (x-1)^k / (x-1) := div_le_div_of_nonneg_right
        (hD _ (by linarith)) (by linarith)
      _ = C / (x-1)^(k+1) := by rw [div_div, pow_succ]
      _ ≤ C * 2^(k+1) / x^(k+1) := shift_bound (by linarith) h _

end E970.Harm.LawAux

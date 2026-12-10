import Submission.Proof.W31.SignedMain

/-!
# The ordinary signed main at a bounded prime endpoint

At level `(w!)^3` all primes strictly below `w` pass in either phase. This
property persists down the tree, so the signed recurrence telescopes to the
strict Euler product. Only the model's deviation from that product remains.
-/
set_option autoImplicit false

namespace Pass31
open Finset Real

/-- Above the factorial-cube threshold neither phase cuts out any prime. -/
theorem kids_eq_primesBelow_of_saturated {s : State}
    (hE : (s.w.factorial : ℝ)^3 ≤ s.E) : s.kids = Nat.primesBelow s.w := by
  ext p
  rw [mem_kids, Nat.mem_primesBelow]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, ?_⟩
  rintro ⟨hpw, hp⟩
  refine ⟨hpw, hp, ?_⟩
  calc
    (p : ℝ)^beta s.σ ≤ (p : ℝ)^3 :=
      pow_le_pow_right₀ (by exact_mod_cast hp.one_le) (by cases s.σ <;> decide)
    _ ≤ (s.w.factorial : ℝ)^3 := by
      exact_mod_cast Nat.pow_le_pow_left (hpw.le.trans (Nat.self_le_factorial s.w)) 3
    _ ≤ s.E := hE

/-- The gap from `p!` to `(p+1)!` pays for the division of the level by `p`. -/
theorem child_saturated {s : State} (hE : (s.w.factorial : ℝ)^3 ≤ s.E)
    {p : ℕ} (hp : p ∈ Nat.primesBelow s.w) :
    ((s.child p).w.factorial : ℝ)^3 ≤ (s.child p).E := by
  obtain ⟨hpw, hpr⟩ := Nat.mem_primesBelow.mp hp
  have h : p.factorial^3 * p ≤ s.w.factorial^3 := calc
    _ ≤ p.factorial^3 * (p+1)^3 := Nat.mul_le_mul_left _
      ((Nat.le_succ p).trans (Nat.le_pow (by decide)))
    _ = (p+1).factorial^3 := by rw [Nat.factorial_succ, mul_pow, mul_comm]
    _ ≤ s.w.factorial^3 := Nat.pow_le_pow_left (Nat.factorial_le hpw) 3
  rw [child_w, child_E, le_div_iff₀ (Nat.cast_pos.mpr hpr.pos)]
  exact le_trans (by exact_mod_cast h) hE

/-- Exact saturation, with no goodness or logarithmic onset required. -/
theorem ordinaryMain_saturated (s : State) (hE : (s.w.factorial : ℝ)^3 ≤ s.E) :
    ordinaryMain s = Profile4.V (log s.w) := by
  calc
    ordinaryMain s = 1 - ∑ p ∈ Nat.primesBelow s.w, ordinaryMain (s.child p) / p := by
      rw [ordinaryMain_rec s, State.recipTransfer, kids_eq_primesBelow_of_saturated hE]
    _ = 1 - ∑ p ∈ Nat.primesBelow s.w, Profile4.V (log p) / p := by
      apply congrArg (1 - ·)
      apply sum_congr rfl
      intro p hp
      rw [ordinaryMain_saturated (s.child p) (child_saturated hE hp), child_w]
    _ = ∏ p ∈ Nat.primesBelow s.w, (1 - 1 / (p : ℝ)) := (Profile4.primesBelow_V_telescope _).symm
    _ = Profile4.V (log s.w) := by
      rcases Nat.eq_zero_or_pos s.w with hw | hw
      · simp [hw, Profile4.V]
      · exact (Profile4.V_log_natCast hw).symm
termination_by s.w
decreasing_by exact Nat.lt_of_mem_primesBelow hp

/-- Uniform in both phases, including the clamped range `1 ≤ param < 2`. -/
theorem ordinaryModel_sub_V_fourth : ∃ K ≥ (0 : ℝ), ∀ s : State, 1 ≤ s.param →
    |ordinaryModel s - Profile4.V (log s.w)| ≤ K / (1+s.param)^4 := by
  obtain ⟨K, hK, hg⟩ := Profile4.G_recip_fourth
  refine ⟨K, hK, ?_⟩
  intro s hu
  have hpos : 0 < 1+s.param := by linarith
  have hv : (1+s.param)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le zero_lt_two (by linarith)
  calc
    |ordinaryModel s - Profile4.V (log s.w)| =
        |Profile4.V (log s.w) * (Profile4.G s.σ s.param - 1)| := by
      rw [ordinaryModel, mul_sub, mul_one]
    _ ≤ |Profile4.G s.σ s.param - 1| := by
      rw [abs_mul, abs_of_pos (Profile4.V_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Profile4.V_le_one _)
    _ ≤ K / (1+s.param)^4 := by
      simpa only [inv_inv, add_sub_cancel_left, inv_pow, div_eq_mul_inv] using
        hg s.σ (inv_pos.mpr hpos) hv

/-- At `ell ≥ 1` the logarithmic summand in the weight is nonnegative. -/
theorem ordinaryWeight_ge_bar {A B : ℝ} {s : State} (hA : 0 ≤ A) (hL : 1 ≤ s.ell) :
    B * Profile4.bar s.param / s.ell^2 ≤ ordinaryWeight A B s := by
  unfold ordinaryWeight Profile4.logWeight
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left
    (mul_nonneg (mul_nonneg hA (log_nonneg hL)) (Profile4.Hc_pos ..).le)) (sq_nonneg _)

/-- Tiny-endpoint terminal estimate for the ordinary signed comparison. The
onset `(W0!)^3` suffices; the multiplier does not grow with the level `s.E`. -/
theorem ordinaryMain_tiny (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (W0 : ℕ) (hW0 : 2 ≤ W0) :
    ∃ d ≥ (1 : ℝ), ∃ ET : ℝ, ∀ s : State, s.Good → ET ≤ s.E → 1 ≤ s.ell → s.w < W0 →
      |ordinaryMain s - ordinaryModel s| ≤ d * ordinaryWeight A B s := by
  obtain ⟨K, hK, herr⟩ := ordinaryModel_sub_V_fourth
  let d := max 1 (K * (log W0)^2 / B)
  have hd : 1 ≤ d := le_max_left ..
  have hbudget : K * (log W0)^2 ≤ d * B := (div_le_iff₀ hB).mp (le_max_right ..)
  have hlogW : 0 ≤ log (W0 : ℝ) := log_nonneg (by exact_mod_cast one_le_two.trans hW0)
  refine ⟨d, hd, (W0.factorial : ℝ)^3, ?_⟩
  intro s hs hE hL hw
  have hsat : (s.w.factorial : ℝ)^3 ≤ s.E :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_left (Nat.factorial_le hw.le) 3) hE
  have hu := Good.one_le_param hs
  have hpos : 0 < 1+s.param := by linarith
  have hlog := log_le_log (Nat.cast_pos.mpr (zero_lt_two.trans_le hs.1)) (Nat.cast_le.mpr hw.le)
  have hlevel : s.ell ≤ (1+s.param) * log W0 := calc
    s.ell = s.param * log s.w := by rw [State.param, div_mul_cancel₀ _ (Good.log_w_pos hs).ne']
    _ ≤ s.param * log W0 := mul_le_mul_of_nonneg_left hlog (zero_le_one.trans hu)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hlogW
  have hsq := pow_le_pow_left₀ (Good.ell_pos hs).le hlevel 2
  rw [mul_pow] at hsq
  have hcoef : K / (1+s.param)^2 ≤ d*B / s.ell^2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hpos) (sq_pos_of_pos (Good.ell_pos hs))).2
    calc
      K * s.ell^2 ≤ K * ((1+s.param)^2 * (log W0)^2) := mul_le_mul_of_nonneg_left hsq hK
      _ = K * (log W0)^2 * (1+s.param)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (sq_nonneg _)
  rw [ordinaryMain_saturated s hsat, abs_sub_comm]
  calc
    _ ≤ K / (1+s.param)^4 := herr s hu
    _ = K / (1+s.param)^2 / (1+s.param)^2 := by rw [div_div, ← pow_add]
    _ ≤ (d*B / s.ell^2) / (1+s.param)^2 := div_le_div_of_nonneg_right hcoef (sq_nonneg _)
    _ = d * (B * Profile4.bar s.param / s.ell^2) := by unfold Profile4.bar; ring
    _ ≤ d * ordinaryWeight A B s :=
      mul_le_mul_of_nonneg_left (ordinaryWeight_ge_bar hA.le hL) (zero_le_one.trans hd)

end Pass31

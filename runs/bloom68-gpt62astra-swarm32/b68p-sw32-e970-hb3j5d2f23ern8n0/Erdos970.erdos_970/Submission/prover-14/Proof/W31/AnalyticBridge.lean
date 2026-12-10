import Submission.Proof.W31.PassState
import Submission.Proof.Profile4.QuadCore

/-! # The exact logarithmic coordinates of a passed prime

`w` is an integer **exclusive** endpoint; the test against `E` is inclusive.
In particular a tie is strict, even when the common endpoint is prime.
This module contains only changes of variables and the conversion of onsets;
it does not estimate a prime sum. -/

namespace Pass31
open Real Finset

lemma cast_beta (σ : Bool) : (beta σ : ℝ) = Profile4.cut σ := by
  cases σ <;> norm_num [beta]

lemma cut_pos (σ : Bool) : 0 < Profile4.cut σ := by cases σ <;> norm_num
lemma cut_le_three (σ : Bool) : Profile4.cut σ ≤ 3 := by cases σ <;> norm_num

/-- Last allowed scaled log-prime. Equivalently `min (log w / ell) (1 / cut σ)`. -/
noncomputable def State.radius (s : State) : ℝ := (max s.param (Profile4.cut s.σ))⁻¹

/-- Include the endpoint only when the power test gives a strictly smaller cutoff. -/
noncomputable def State.quadClosed (s : State) : Bool := decide (s.param < Profile4.cut s.σ)

lemma radius_pos (s : State) : 0 < s.radius :=
  inv_pos.mpr ((cut_pos s.σ).trans_le (le_max_right ..))

lemma radius_le_inv_cut (s : State) : s.radius ≤ (Profile4.cut s.σ)⁻¹ :=
  inv_anti₀ (cut_pos s.σ) (le_max_right ..)

lemma Good.radius_eq_min {s : State} (hs : s.Good) :
    s.radius = min (log s.w / s.ell) (1 / Profile4.cut s.σ) := by
  have hu := zero_lt_one.trans_le (Good.one_le_param hs)
  rw [← inv_div, ← State.param, one_div, State.radius]
  rcases le_total s.param (Profile4.cut s.σ) with h | h
  · rw [max_eq_right h, min_eq_right (inv_anti₀ hu h)]
  · rw [max_eq_left h, min_eq_left (inv_anti₀ (cut_pos _) h)]

lemma Good.ell_mul_radius {s : State} (hs : s.Good) :
    s.ell * s.radius = min (log s.w) (s.ell / Profile4.cut s.σ) := by
  rw [(Good.radius_eq_min hs), mul_min_of_nonneg _ _ (Good.ell_pos hs).le,
    ← mul_div_assoc, mul_div_cancel_left₀ _ (Good.ell_pos hs).ne', one_div, ← div_eq_mul_inv]

lemma Good.ell_div_param {s : State} (hs : s.Good) : s.ell / s.param = log s.w := by
  rw [State.param, div_div_eq_mul_div, mul_div_cancel_left₀ _ (Good.ell_pos hs).ne']

lemma quadClosed_iff_param_lt (s : State) : s.quadClosed = true ↔ s.param < Profile4.cut s.σ := by
  simp [State.quadClosed]

lemma Good.quadClosed_iff {s : State} (hs : s.Good) :
    s.quadClosed = true ↔ s.ell / Profile4.cut s.σ < log s.w := by
  rw [quadClosed_iff_param_lt, State.param, div_lt_iff₀ (Good.log_w_pos hs),
    div_lt_iff₀ (cut_pos _), mul_comm]

/-- Rewriting the inclusive child power constraint via a log is exact. -/
lemma Good.pow_le_iff_log_le {s : State} (hs : s.Good) {p : ℕ} (hp : p.Prime) :
    (p : ℝ)^beta s.σ ≤ s.E ↔ log p ≤ s.ell / Profile4.cut s.σ := by
  have hE := (Nat.cast_pos.mpr (zero_lt_two.trans_le hs.1)).trans_le hs.2
  rw [← log_le_log_iff (pow_pos (Nat.cast_pos.mpr hp.pos) _) hE, log_pow,
    cast_beta, le_div_iff₀ (cut_pos _), mul_comm, State.ell]

/-- The precise finite set underlying both quadrature operators, including their last prime. -/
theorem Good.kids_eq_primeCut {s : State} (hs : s.Good) :
    s.kids = Profile4.primeCut s.quadClosed (s.ell * s.radius) := by
  ext p
  rw [mem_kids, Profile4.mem_primeCut]
  by_cases hp : p.Prime
  · have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hw0 : (0:ℝ) < s.w := Nat.cast_pos.mpr (zero_lt_two.trans_le hs.1)
    have hw : p < s.w ↔ log p < log s.w :=
      (Nat.cast_lt (α := ℝ)).symm.trans (log_lt_log_iff hp0 hw0).symm
    rw [hw, Good.pow_le_iff_log_le hs hp, (Good.ell_mul_radius hs)]
    simp only [hp, true_and]
    by_cases h : s.quadClosed = true
    · have hcut := (Good.quadClosed_iff hs).mp h
      rw [if_pos h, min_eq_right hcut.le, ← log_le_iff_le_exp hp0]
      exact ⟨And.right, fun h' ↦ ⟨h'.trans_lt hcut, h'⟩⟩
    · have hcut := le_of_not_gt (fun ht ↦ h ((Good.quadClosed_iff hs).mpr ht))
      rw [if_neg h, min_eq_left hcut, ← log_lt_iff_lt_exp hp0]
      exact ⟨And.left, fun h' ↦ ⟨h', h'.le.trans hcut⟩⟩
  · simp [hp]

/-- Child parameter in the scaled coordinate `v = log p / ell`. -/
theorem param_child_eq_vprime {s : State} {p : ℕ} (hp : p ∈ s.kids) :
    (s.child p).param = (Profile4.vprime s.ell p)⁻¹ - 1 := by
  have hlog := log_pos (Nat.one_lt_cast.mpr (mem_kids.mp hp).2.1.one_lt : (1:ℝ) < p)
  rw [State.param, ell_child hp, child_w, Profile4.vprime, inv_div, sub_div, div_self hlog.ne']

theorem Good.ell_child_eq_mul {s : State} (hs : s.Good) {p : ℕ} (hp : p ∈ s.kids) :
    (s.child p).ell = s.ell * (1 - Profile4.vprime s.ell p) := by
  rw [ell_child hp, Profile4.vprime, mul_sub, mul_one, ← mul_div_assoc,
    mul_div_cancel_left₀ _ (Good.ell_pos hs).ne']

theorem Good.ell_div_child {s : State} (hs : s.Good) {p : ℕ} (hp : p ∈ s.kids) :
    s.ell / (s.child p).ell = (1 - Profile4.vprime s.ell p)⁻¹ := by
  rw [Good.ell_child_eq_mul hs hp, div_mul_eq_div_div, div_self (Good.ell_pos hs).ne', one_div]

/-- Both phases use the *opposite* child component. This is an equality for any profile and
any natural degree, not an asymptotic and not just for `Hc`. -/
theorem Good.Q_eq_profileQ {s : State} (hs : s.Good) (j : ℕ) (g : Bool → ℝ → ℝ) :
    Q j g s = Profile4.Q j s.quadClosed s.ell s.radius (g (!s.σ)) := by
  rw [Q, Profile4.Q, ← (Good.kids_eq_primeCut hs)]
  exact sum_congr rfl (fun p hp ↦ by rw [Good.ell_div_child hs hp, inv_pow, param_child_eq_vprime hp])

theorem Good.Q_eq_quad {s : State} (hs : s.Good) (j : ℕ) (g : Bool → ℝ → ℝ) :
    Q j g s = Profile4.quad s.quadClosed s.ell s.radius (Profile4.qtest j (g (!s.σ))) :=
  (Good.Q_eq_profileQ hs j g).trans (Profile4.Q_eq_quad _ _ (Good.ell_pos hs) _ _)

lemma Hc_inv_radius (s : State) : Profile4.Hc s.σ s.radius⁻¹ = Profile4.Hc s.σ s.param := by
  rw [State.radius, inv_inv]
  rcases le_total s.param (Profile4.cut s.σ) with h | h
  · rw [max_eq_right h, Profile4.Hc_of_le_cut _ le_rfl, Profile4.Hc_of_le_cut _ h]
  · rw [max_eq_left h]

lemma bar_eq_b (u : ℝ) : Profile4.bar u = b u := by simp only [Profile4.bar, b, one_div]

/-- A passed child always satisfies the natural domain condition for the ordinary signed
profile (`s ≥ 2` in the lower phase, `s ≥ 1` in the upper phase). -/
theorem Good.lo_le_param_child {s : State} (hs : s.Good) {p : ℕ} (hp : p ∈ s.kids) :
    Profile4.lo (s.child p).σ ≤ (s.child p).param := by
  have hp' := (mem_kids.mp hp).2.1
  have h := (le_div_iff₀ (cut_pos _)).mp ((Good.pow_le_iff_log_le hs hp').mp (mem_kids.mp hp).2.2)
  have hlog := log_pos (Nat.one_lt_cast.mpr hp'.one_lt : (1:ℝ) < p)
  have hcut : Profile4.cut s.σ ≤ s.ell / log p := (le_div_iff₀ hlog).mpr (by simpa [mul_comm] using h)
  have hid : Profile4.lo (!s.σ) = Profile4.cut s.σ - 1 := by cases s.σ <;> norm_num
  rw [child_σ, hid, param_child_eq_vprime hp, Profile4.vprime, inv_div]
  exact sub_le_sub_right hcut _

/-- Turn dimensionless lower bounds on `L` and on the last unscaled log-prime `L*r`
into ordinary lower bounds on energy and integer endpoint, chosen *before* the state. -/
theorem exists_quad_onsets (L₀ U₀ : ℝ) (hU : 0 ≤ U₀) :
    ∃ E₀ > (0 : ℝ), ∃ W₀ : ℕ, 2 ≤ W₀ ∧ ∀ s : State, s.Good → E₀ ≤ s.E → W₀ ≤ s.w →
      L₀ ≤ s.ell ∧ U₀ ≤ s.ell * s.radius := by
  refine ⟨exp (max L₀ (3*U₀)), exp_pos _, max 2 ⌈exp U₀⌉₊, le_max_left .., ?_⟩
  intro s hs hE hw
  have he := (Nat.cast_pos.mpr (zero_lt_two.trans_le hs.1)).trans_le hs.2
  have hL : max L₀ (3*U₀) ≤ s.ell := (le_log_iff_exp_le he).mpr hE
  refine ⟨(le_max_left ..).trans hL, ?_⟩
  rw [(Good.ell_mul_radius hs), le_min_iff]
  exact ⟨(le_log_iff_exp_le (Nat.cast_pos.mpr (zero_lt_two.trans_le hs.1))).mpr
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans hw))),
    (le_div_iff₀ (cut_pos _)).mpr ((mul_le_mul_of_nonneg_left (cut_le_three _) hU).trans
      (by rw [mul_comm]; exact (le_max_right ..).trans hL))⟩

end Pass31

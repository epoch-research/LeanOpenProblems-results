import Submission.Proof.Profile4.Common

/-! # Construction of the two delay profiles by the method of steps -/

set_option autoImplicit false
noncomputable section

namespace Profile4
open Set Filter MeasureTheory
open scoped Topology

private lemma two_le_cut (b : Bool) : 2 ≤ cut b := by cases b <;> norm_num
private lemma cut_le_three (b : Bool) : cut b ≤ 3 := by cases b <;> norm_num
private lemma denom_pos (x : ℝ) : 0 < max 1 x := zero_lt_one.trans_le (le_max_left ..)

private def seed (b : Bool) (x : ℝ) : ℝ := (if b then 2 else 0) / max 1 x

/-- Clamp the integral at its left endpoint and the denominator away from zero. -/
private def step (f : Bool → ℝ → ℝ) (b : Bool) (x : ℝ) : ℝ :=
  ((if b then 2 else 0) + ∫ t in (cut b - 1)..(max (cut b - 1) (x - 1)), f (!b) t) /
    max 1 x

private lemma step_of_le_cut (f : Bool → ℝ → ℝ) (b : Bool) (x : ℝ) (hx : x ≤ cut b) :
    step f b x = seed b x := by
  simp [step, seed, max_eq_left (sub_le_sub_right hx 1)]

private lemma continuous_step {f : Bool → ℝ → ℝ} (hf : ∀ b, Continuous (f b)) (b : Bool) :
    Continuous (step f b) := by
  have h : Continuous (fun y : ℝ ↦ ∫ t in (cut b - 1)..y, f (!b) t) :=
    (intervalIntegral.differentiable_integral_of_continuous (hf (!b))).continuous
  exact (continuous_const.add (h.comp (continuous_const.max (continuous_id.sub continuous_const)))).div
    (continuous_const.max continuous_id) (fun x ↦ (denom_pos x).ne')

private lemma step_congr {f g : Bool → ℝ → ℝ} (b : Bool) (x : ℝ)
    (h : ∀ t ≤ max (cut b - 1) (x - 1), f (!b) t = g (!b) t) : step f b x = step g b x := by
  unfold step
  congr 2
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (le_max_left ..)] at ht
  exact h t ht.2

private def stage : ℕ → Bool → ℝ → ℝ
  | 0 => seed
  | n + 1 => step (stage n)

private lemma continuous_stage (n : ℕ) : ∀ b, Continuous (stage n b) := by
  induction n with
  | zero =>
    intro b
    exact continuous_const.div (continuous_const.max continuous_id) (fun x ↦ (denom_pos x).ne')
  | succ n ih => exact continuous_step ih

/-- Once stage `n` is reached the entire ray `x ≤ n + 2` no longer changes. -/
private lemma stage_stable (n m : ℕ) (hnm : n ≤ m) (b : Bool) (x : ℝ) (hx : x ≤ (n : ℝ) + 2) :
    stage n b x = stage m b x := by
  induction n generalizing m b x with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      have hx' : x ≤ 2 := by simpa using hx
      exact (step_of_le_cut (stage m) b x (hx'.trans (two_le_cut b))).symm
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      apply step_congr
      intro t ht
      have h₁ : cut b - 1 ≤ (n : ℝ) + 2 := by linarith [cut_le_three b, Nat.cast_nonneg (α := ℝ) n]
      have h₂ : x - 1 ≤ (n : ℝ) + 2 := by rw [Nat.cast_succ] at hx; linarith
      exact ih m (Nat.le_of_succ_le_succ hnm) (!b) t (ht.trans (max_le h₁ h₂))

/-- At each point pick a stage already past that point. -/
private def glued (b : Bool) (x : ℝ) : ℝ := stage ⌈x⌉₊ b x

private lemma glued_eq_stage (n : ℕ) (b : Bool) {x : ℝ} (hx : x ≤ (n : ℝ)) :
    glued b x = stage n b x :=
  stage_stable _ n (Nat.ceil_le.mpr hx) b x (by linarith [Nat.le_ceil x])

private lemma continuous_glued (b : Bool) : Continuous (glued b) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt x
  apply (continuous_stage n b).continuousAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hn] with t ht
  exact glued_eq_stage n b ht.le

private lemma glued_fixed (b : Bool) (x : ℝ) : glued b x = step glued b x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (cut b - 1) x)
  have hx : x ≤ (n : ℝ) := (le_max_right ..).trans hn.le
  have htop : max (cut b - 1) (x - 1) ≤ (n : ℝ) :=
    (max_le_max_left _ (by linarith : x - 1 ≤ x)).trans hn.le
  calc
    glued b x = stage (n + 1) b x := glued_eq_stage _ b (by push_cast; linarith)
    _ = step (stage n) b x := rfl
    _ = step glued b x := step_congr b x fun t ht ↦ (glued_eq_stage n (!b) (ht.trans htop)).symm

/-- A continuous pair of raw profiles, with the extension below one given by constants. -/
noncomputable def rawProfile : Raw where
  g := glued
  cont := continuous_glued
  left b x hx hcut := by
    rw [glued_fixed b x, step_of_le_cut _ b x hcut, seed, max_eq_right hx]
    exact mul_div_cancel₀ _ (zero_lt_one.trans_le hx).ne'
  eq_int b x hcut := by
    have hx : 1 ≤ x := by linarith [two_le_cut b]
    rw [glued_fixed b x, step, max_eq_right (sub_le_sub_right hcut 1), max_eq_right hx]
    exact mul_div_cancel₀ _ (zero_lt_one.trans_le hx).ne'

theorem exists_raw : Nonempty Raw := ⟨rawProfile⟩

/-- The clamped equation holds everywhere, not just on the natural domain of the profiles. -/
theorem rawProfile_eq_clamped (b : Bool) (x : ℝ) :
    rawProfile.g b x = ((if b then 2 else 0) +
      ∫ t in (cut b - 1)..(max (cut b - 1) (x - 1)), rawProfile.g (!b) t) / max 1 x :=
  glued_fixed b x

theorem rawProfile_of_le_cut (b : Bool) {x : ℝ} (hx : x ≤ cut b) :
    rawProfile.g b x = (if b then 2 else 0) / max 1 x :=
  (glued_fixed b x).trans (step_of_le_cut glued b x hx)

private lemma seed_bounds (b : Bool) (x : ℝ) : seed b x ∈ Icc 0 2 := by
  constructor
  · exact div_nonneg (by cases b <;> norm_num) (denom_pos x).le
  · apply (div_le_iff₀ (denom_pos x)).mpr
    have h : (if b then (2 : ℝ) else 0) ≤ 2 := by cases b <;> norm_num
    linarith [le_max_left (1 : ℝ) x]

private lemma stage_bounds (n : ℕ) : ∀ b x, stage n b x ∈ Icc 0 2 := by
  induction n with
  | zero => exact seed_bounds
  | succ n ih =>
    intro b x
    change step (stage n) b x ∈ Icc 0 2
    by_cases hx : x ≤ cut b
    · rw [step_of_le_cut _ _ _ hx]
      exact seed_bounds b x
    have hc : cut b ≤ x := le_of_not_ge hx
    have hab := sub_le_sub_right hc 1
    have hx₁ : 1 ≤ x := by linarith [two_le_cut b]
    rw [step, max_eq_right hab, max_eq_right hx₁]
    constructor
    · exact div_nonneg (add_nonneg (by cases b <;> norm_num)
        (intervalIntegral.integral_nonneg_of_forall hab (fun t ↦ (ih (!b) t).1))) (zero_le_one.trans hx₁)
    · apply (div_le_iff₀ (zero_lt_one.trans_le hx₁)).mpr
      have hi : (∫ t in (cut b - 1)..(x - 1), stage n (!b) t) ≤
          ∫ _ in (cut b - 1)..(x - 1), (2 : ℝ) :=
        intervalIntegral.integral_mono hab ((continuous_stage n (!b)).intervalIntegrable ..)
          (continuous_const.intervalIntegrable ..) (fun t ↦ (ih (!b) t).2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hi
      have h : (if b then (2 : ℝ) else 0) ≤ 2 := by cases b <;> norm_num
      linarith [two_le_cut b]

/-- The construction stays in the interval `[0, 2]` on the entire real line. -/
theorem rawProfile_bounds (b : Bool) (x : ℝ) : 0 ≤ rawProfile.g b x ∧ rawProfile.g b x ≤ 2 :=
  stage_bounds ⌈x⌉₊ b x

/-- The initial upper mass is never lost: the integral only adds a nonnegative term. -/
theorem rawProfile_upper_ge (x : ℝ) : 2 / max 1 x ≤ rawProfile.g true x := by
  rw [rawProfile_eq_clamped]
  apply div_le_div_of_nonneg_right _ (denom_pos x).le
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall (le_max_left ..)
    (fun t ↦ (rawProfile_bounds false t).1))

end Profile4

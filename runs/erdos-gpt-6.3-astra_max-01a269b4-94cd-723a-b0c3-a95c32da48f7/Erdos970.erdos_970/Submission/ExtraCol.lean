import Submission.ExtraDef

/-! # A sieve bound for a single medium prime -/

set_option autoImplicit false
noncomputable section
namespace E970
open Real Finset Filter

/-- Over the medium range the progression is long enough to keep a quarter
of the logarithm, but short enough for the original cutoff to reach its square root. -/
private lemma medium_lengths :
    ∀ᶠ X : ℝ in atTop, ∀ P Y : ℝ, √X/2 < P → P ≤ edge X →
      X/P ≤ Y → Y ≤ X/P + 1 →
      log X / 4 ≤ log Y ∧ Y ≤ 2*(X/P) ∧ √Y ≤ (rootCut X : ℝ) := by
  filter_upwards [eventually_ge_atTop (256 : ℝ), tendsto_log_atTop.eventually
    (isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1/8 by norm_num))] with X hX hs
  intro P Y hlo hhi hYl hYu
  have hx : 0 < X := by linarith only [hX]
  have hL := log_pos (show 1 < X by linarith only [hX])
  have hr := sqrt_pos.mpr hx
  have hp : 0 < P := by linarith only [hr, hlo]
  have he : log (log X) ≤ 1/8 * log X := by
    apply (le_abs_self _).trans
    simpa only [id_eq, Real.norm_eq_abs, abs_of_pos hL] using hs
  have hlog : log X / 4 ≤ log (X/P) := by
    have h := log_le_log hp hhi
    rw [edge, log_mul hr.ne' (by positivity), log_sqrt hx.le, log_pow] at h
    push_cast at h
    rw [log_div hx.ne' hp.ne']
    linarith only [h, he]
  have h1 : 1 ≤ X/P := (log_nonneg_iff (div_pos hx hp)).mp (by linarith only [hlog, hL])
  have h2 : Y ≤ 2*(X/P) := by linarith only [h1, hYu]
  refine ⟨hlog.trans (log_le_log (div_pos hx hp) hYl), h2, ?_⟩
  have hsmall : X/P ≤ 2*√X := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [sq_sqrt hx.le, mul_le_mul_of_nonneg_left hlo.le hr.le]
  have h16 : 16 ≤ √X := (le_sqrt (by norm_num) hx.le).mpr (by linarith only [hX])
  calc
    √Y ≤ √X/2 := by
      refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith only [h2, hsmall, mul_le_mul_of_nonneg_left h16 hr.le]
    _ ≤ (rootCut X : ℝ) := by
      unfold rootCut
      linarith only [Nat.lt_floor_add_one (√X), h16]

/-- Pull the progression modulo `p` back to an ordinary sifted interval. -/
theorem medium_column (hs : SelBound) : MediumColumn := by
  obtain ⟨C, hC⟩ := hs
  obtain ⟨M, hM⟩ := eventually_atTop.mp hC
  filter_upwards [medium_lengths, eventually_gt_atTop (1 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop (4*M), tendsto_log_atTop.eventually_ge_atTop (4*C)]
    with X hlen hx hMX hCX
  intro a p hp
  obtain ⟨hmem, hroot⟩ := mem_filter.mp hp
  obtain ⟨hpp, hlo, hhi⟩ := mem_pr.mp hmem
  have hrough : ∀ q ∈ Nat.primesBelow (rootCut X), ¬ q ∣ p := by
    intro q hq hdvd
    obtain ⟨hqz, hqp⟩ := Nat.mem_primesBelow.mp hq
    exact (hqz.trans_le hroot).ne ((Nat.prime_dvd_prime_iff_eq hqp hpp).mp hdvd)
  have hfactor := col_factor X a p 1 (rootCut X) hpp.pos hrough
  rw [mul_one] at hfactor
  let Y := Tree.pulled X a p
  obtain ⟨hYl, hYu⟩ := Tree.pulled_bounds X a hpp.pos
  obtain ⟨hlog, hsmall, hcut⟩ := hlen p Y hlo hhi hYl hYu
  have hx0 := zero_lt_one.trans hx
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
  have hy : 0 < Y := (div_pos hx0 hp0).trans_le hYl
  have hL := log_pos hx
  have hly : 0 < log Y := by linarith only [hL, hlog]
  have hm : M ≤ Y := by linarith only [hMX, hlog, log_le_self hy.le]
  have hc : C ≤ log Y := by linarith only [hCX, hlog]
  have herr : C*Y/(log Y)^2 ≤ Y/log Y := by
    calc
      _ ≤ log Y * Y / (log Y)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hy.le) (sq_nonneg _)
      _ = _ := by field_simp
  calc
    col X a p (rootCut X) = col Y (shift a p) 1 (rootCut X) := hfactor
    _ ≤ 2*Y/log Y + C*Y/(log Y)^2 := hM Y hm (shift a p) (rootCut X) hcut
    _ ≤ 2*Y/log Y + Y/log Y := add_le_add le_rfl herr
    _ = 3*Y/log Y := by ring
    _ ≤ 3*(2*(X/p)) / (log X / 4) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsmall (by norm_num))
        (by positivity) hlog
    _ = (24*X/log X) * (1/(p:ℝ)) := by field_simp; ring

end E970

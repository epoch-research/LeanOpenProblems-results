import Submission.Proof.Profile4.Quadrature

/-!
# A finite log barrier on the prime children

At degree two the `Hc` profile is resonant: its transfer agrees with the parent
up to quadrature error. The decrease in `log L` at each child provides positive
slack on bounded shapes. For large shapes the elementary `bar` contracts instead.
-/
set_option autoImplicit false
noncomputable section
namespace Profile4
open Real Finset Filter
open scoped Topology

/-- Degree-two weight with a logarithmic correction on the resonant profile. -/
def logWeight (A B : ℝ) (b : Bool) (L s : ℝ) : ℝ :=
  (A * log L * Hc b s + B * bar s) / L^2

/-- The logarithm lost in the transfer to the children, after removing `L⁻²`. -/
private def logMoment (b cl : Bool) (L r : ℝ) : ℝ :=
  ∑ p ∈ primeCut cl (L*r), (1/(p : ℝ)) / (1-vprime L p)^2 *
    Hc (!b) ((vprime L p)⁻¹-1) * (-log (1-vprime L p))

private lemma logMoment_nonneg (b cl : Bool) {L r : ℝ} (hL : 0 < L) (hr : r ≤ 1/2) :
    0 ≤ logMoment b cl L r := by
  apply sum_nonneg
  intro p hp
  obtain ⟨_, hv, hvr⟩ := mem_vprime hL hp
  have hlog : 0 ≤ -log (1-vprime L p) :=
    neg_nonneg.mpr (log_nonpos (by linarith) (by linarith))
  exact mul_nonneg (mul_nonneg (by positivity) (Hc_pos ..).le) hlog

/-- Exact finite log split, valid for either endpoint convention. -/
private lemma sum_logWeight_mul_sq (A B : ℝ) (b cl : Bool) {L r : ℝ}
    (hL : 0 < L) (hr : r ≤ 1/2) :
    (∑ p ∈ primeCut cl (L*r), (1/(p : ℝ)) * logWeight A B (!b)
      (L*(1-vprime L p)) ((vprime L p)⁻¹-1)) * L^2 =
    A * log L * Q 2 cl L r (Hc (!b)) - A * logMoment b cl L r + B * Q 2 cl L r bar := by
  simp only [Q, logMoment, sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hp', _, hvr⟩ := mem_vprime hL hp
  have hw : 0 < 1-vprime L p := by linarith
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp'.ne_zero
  rw [logWeight, log_mul hL.ne' hw.ne']
  field_simp [hL.ne', hw.ne', hp0]
  ring

private lemma radius_sq_le_bar (b : Bool) {s : ℝ} (hs : 1 ≤ s) :
    ((max s (cut b))⁻¹)^2 ≤ 4*bar s := by
  have hm : 0 < max s (cut b) := (zero_lt_one.trans_le hs).trans_le (le_max_left ..)
  have hpos : 0 < 1+s := by linarith
  rw [bar, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hpos), ← mul_pow]
  have h : (max s (cut b))⁻¹*(1+s) ≤ 2 := by
    rw [← div_eq_inv_mul, div_le_iff₀ hm]
    linarith only [hs, le_max_left s (cut b)]
  calc _ ≤ (2 : ℝ)^2 := pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr hm).le hpos.le) h 2
       _ = 4 := by norm_num

/-- The cap may sit on the plateau, but the parent in this estimate is always
at the original shape `s`. -/
private lemma clamped_Hc_error : ∃ K ≥ (0 : ℝ), ∀ (b cl : Bool) {L s : ℝ},
    0 < L → 1 ≤ s → let r := (max s (cut b))⁻¹
    |Q 2 cl L r (Hc (!b)) - Hc b s| ≤ K*bar s/L := by
  obtain ⟨C,hC,hq⟩ := Q_two_Hc_error
  refine ⟨C*4, by positivity, ?_⟩
  intro b cl L s hL hs r
  have hk : 0 < cut b := by cases b <;> norm_num
  have hr : 0 < r := inv_pos.mpr (hk.trans_le (le_max_right ..))
  have hc : r ≤ (cut b)⁻¹ := inv_anti₀ hk (le_max_right ..)
  have he : Hc b r⁻¹ = Hc b s := by simp only [r, inv_inv, Hc, Raw.H_at_max]
  have h := hq b cl hL hr hc
  rw [he] at h
  apply h.trans (div_le_div_of_nonneg_right _ hL.le)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (radius_sq_le_bar b hs) hC

private lemma Q_two_bar_bounded : ∃ D ≥ (0 : ℝ), ∀ (cl : Bool) {L r : ℝ},
    1 ≤ L → 0 ≤ r → r ≤ 1/2 → Q 2 cl L r bar ≤ D := by
  obtain ⟨C, hC, hq⟩ := Q_bar_upper
  refine ⟨2+C, by positivity, ?_⟩
  intro cl L r hL hr hhalf
  have hLpos := zero_lt_one.trans_le hL
  have hw : 0 < 1-r := by linarith
  apply (hq 2 (by decide) cl hLpos hr hhalf).trans (add_le_add ?_ ?_)
  · apply (div_le_iff₀ (by positivity : 0 < 2*(1-r)^2)).2
    calc r^2 ≤ (1-r)^2 := pow_le_pow_left₀ hr (by linarith) 2
         _ ≤ _ := by linarith only [sq_nonneg (1-r)]
  · exact (div_le_iff₀ hLpos).2 (mul_le_mul_of_nonneg_left (by linarith) hC)

private lemma log_error_small (K : ℝ) : ∃ T : ℝ, ∀ L ≥ T, K * (log L/L) < 1 := by
  have h : Tendsto (fun L : ℝ ↦ log L/L) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h' : Tendsto (fun L : ℝ ↦ K * (log L/L)) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul K
  exact eventually_atTop.mp (h'.eventually_lt_const zero_lt_one)

/-- **Finite resonance-corrected log barrier.** For any prescribed error `C`,
fixed positive weights and thresholds work simultaneously for every shape
`s ≥ 1`, both states, and both endpoint conventions. The absolute prime cap
`L*r` need only exceed the fixed contraction threshold `W0`. -/
theorem log_barrier (C : ℝ) (hC : 0 ≤ C) :
    ∃ A > (0 : ℝ), ∃ B > (0 : ℝ), ∃ L0 > (0 : ℝ), ∃ W0 > (0 : ℝ),
    ∀ L ≥ L0, ∀ (b cl : Bool) (s : ℝ), 1 ≤ s → let r := (max s (cut b))⁻¹
      W0 ≤ L*r → C*bar s/L^2 +
        (∑ p ∈ primeCut cl (L*r), (1/(p : ℝ)) * logWeight A B (!b)
          (L*(1-vprime L p)) ((vprime L p)⁻¹-1)) ≤ logWeight A B b L s := by
  obtain ⟨K, _, hqH⟩ := clamped_Hc_error
  obtain ⟨D, hD, hqBar⟩ := Q_two_bar_bounded
  obtain ⟨W0, hW0, hcontract⟩ := Q_bar_contraction
  obtain ⟨η, hη, T, _, hslack⟩ := compact_Hc_slack 16 (by norm_num)
  -- First pay for the residual in the tail; then pay for the possible bar loss on the compact.
  let B := 8*(C+1)
  have hB : 0 < B := by dsimp only [B]; positivity
  have htail : C+1 ≤ B/4 := by dsimp only [B]; linarith only [hC]
  let A := (B*D+C+1)/η
  have hA : 0 < A := by dsimp only [A]; positivity
  have hAη : A*η = B*D+C+1 := div_mul_cancel₀ _ hη.ne'
  obtain ⟨E, hE⟩ := log_error_small (A*K)
  refine ⟨A, hA, B, hB, max 1 (max T E), zero_lt_one.trans_le (le_max_left ..), W0, hW0, ?_⟩
  intro L hL b cl s hs r hU
  have hL1 : 1 ≤ L := (le_max_left ..).trans hL
  have hLpos := zero_lt_one.trans_le hL1
  have hTE := (le_max_right 1 (max T E)).trans hL
  have hk : 0 < cut b := by cases b <;> norm_num
  have hmax := hk.trans_le (le_max_right s (cut b))
  have hr : 0 < r := inv_pos.mpr hmax
  have hrhalf : r ≤ 1/2 := (inv_anti₀ hk (le_max_right s _)).trans (by cases b <;> norm_num)
  have hbar : 0 < bar s := inv_pos.mpr (sq_pos_of_pos (by linarith : 0 < 1+s))
  -- The log-amplified quadrature error costs less than one copy of `bar s` uniformly in s.
  have herr : A * log L * (Q 2 cl L r (Hc (!b)) - Hc b s) < bar s := calc
    _ ≤ (A * log L) * (K*bar s/L) := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hqH b cl hLpos hs)) (mul_nonneg hA.le (log_nonneg hL1))
    _ = (A*K * (log L/L)) * bar s := by ring
    _ < 1 * bar s := mul_lt_mul_of_pos_right (hE L ((le_max_right T E).trans hTE)) hbar
    _ = _ := one_mul _
  have hk16 : cut b ≤ 16 := by cases b <;> norm_num
  have habsorb : (C+1)*bar s ≤ A*logMoment b cl L r + B*(bar s - Q 2 cl L r bar) := by
    by_cases h16 : 16 ≤ s
    · have hcap : r⁻¹ = s := by simp only [r, inv_inv, max_eq_left (hk16.trans h16)]
      have hrsmall : r ≤ 1/16 := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) (h16.trans (le_max_left ..))
      have hc := hcontract 2 (by decide) cl hLpos hr hrsmall hU
      rw [hcap] at hc
      linarith only [mul_le_mul_of_nonneg_left hc hB.le,
        mul_le_mul_of_nonneg_right htail hbar.le, mul_nonneg hA.le (logMoment_nonneg b cl hLpos hrhalf)]
    · have hr16 : 1/16 ≤ r := by
        rw [one_div]
        exact inv_anti₀ hmax (max_le (le_of_not_ge h16) hk16)
      have hm : η ≤ logMoment b cl L r :=
        (hslack L ((le_max_left T E).trans hTE) b cl r ⟨hr16, hrhalf⟩).2
      have hpay := mul_le_mul_of_nonneg_left hm hA.le
      rw [hAη] at hpay
      have hbar1 : bar s ≤ 1 := (inv_le_one₀ (sq_pos_of_pos (by linarith : 0 < 1+s))).2
        (one_le_pow₀ (by linarith : 1 ≤ 1+s))
      linarith only [hpay, mul_le_mul_of_nonneg_left (hqBar cl hL1 hr.le hrhalf) hB.le,
        mul_le_of_le_one_right (show 0 ≤ C+1 by linarith) hbar1, mul_nonneg hB.le hbar.le]
  change C*bar s/L^2 + _ ≤ (A * log L * Hc b s + B * bar s)/L^2
  apply (le_div_iff₀ (sq_pos_of_pos hLpos)).2
  rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hLpos.ne'), sum_logWeight_mul_sq A B b cl hLpos hrhalf]
  linarith only [herr, habsorb]

end Profile4

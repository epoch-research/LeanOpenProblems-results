import Submission.PositiveGap.Primes

/-!
# Sharp prime supply on logarithmic-boundary dyadic intervals

For every fixed logarithmic window, the number of consecutive-prime gap
candidates is asymptotically at least `(1-o(1)) X/log X`.  This formulation
allows the upper bound on the extracted limit to approach 1.
-/

open Filter Real Finset Set
open scoped Topology BigOperators Asymptotics
set_option maxHeartbeats 10000000

namespace PositiveGap.SharpSupply

open PositiveGap.Primes GPY.Bridge GPY.MomentComponents

theorem tendsto_log_nat_div_nat :
    Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq] using
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop)

theorem tendsto_window_div_nat (eta : ℝ) (heta : 0 < eta) :
    Tendsto (fun X : ℕ => (window eta X : ℝ) / (X : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_window_ratio eta heta).mul tendsto_log_nat_div_nat
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hlog : Real.log (X : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < X by omega)))
  field_simp

theorem tendsto_log_two_ratio :
    Tendsto (fun X : ℕ => Real.log (2 * (X : ℝ)) / Real.log (X : ℝ)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun X : ℕ => (Real.log (X : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hlim : Tendsto (fun X : ℕ => 1 + Real.log 2 * (Real.log (X : ℝ))⁻¹)
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.add (hi.const_mul (Real.log 2))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  have hlog0 : Real.log (X : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < X by omega)))
  rw [Real.log_mul (by norm_num) hX0]
  field_simp
  ring

/-- PNT for the difference of theta on the dyadic interval after removing
one logarithmic left boundary. -/
theorem tendsto_theta_difference (eta : ℝ) (heta : 0 < eta) :
    Tendsto (fun X : ℕ =>
      (Chebyshev.theta (2 * (X : ℝ)) -
        Chebyshev.theta ((X + window eta X : ℕ) : ℝ)) / (X : ℝ))
      atTop (𝓝 1) := by
  let Y : ℕ → ℕ := fun X => X + window eta X
  let Z : ℕ → ℕ := fun X => 2 * X
  have hYT : Tendsto Y atTop atTop :=
    tendsto_atTop_mono (fun X => by dsimp [Y]; omega) tendsto_id
  have hZT : Tendsto Z atTop atTop :=
    tendsto_atTop_mono (fun X => by dsimp [Z]; omega) tendsto_id
  have hYX : Tendsto (fun X : ℕ => (Y X : ℝ) / (X : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add (tendsto_window_div_nat eta heta)
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
    dsimp [Y]
    push_cast
    field_simp
  have hY : Tendsto (fun X : ℕ => Chebyshev.theta (Y X : ℝ) / (X : ℝ)) atTop (𝓝 1) := by
    have h := (theta_ratio.comp hYT).mul hYX
    simp only [one_mul] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hY0 : (Y X : ℝ) ≠ 0 := by
      have hy : 0 < Y X := by dsimp [Y]; omega
      exact_mod_cast hy.ne'
    dsimp only [Function.comp_def]
    field_simp
  have hZ : Tendsto (fun X : ℕ => Chebyshev.theta (2 * (X : ℝ)) / (X : ℝ)) atTop (𝓝 2) := by
    have h := (theta_ratio.comp hZT).const_mul 2
    norm_num at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
    dsimp only [Function.comp_def, Z]
    push_cast
    field_simp
  have hdiff := hZ.sub hY
  norm_num at hdiff
  apply hdiff.congr'
  filter_upwards [] with X
  dsimp [Y]
  ring

/-- A concrete lower comparison tends to one. -/
theorem tendsto_candidate_lower (eta : ℝ) (heta : 0 < eta) :
    Tendsto (fun X : ℕ =>
      ((Chebyshev.theta (2 * (X : ℝ)) -
          Chebyshev.theta ((X + window eta X : ℕ) : ℝ)) / (X : ℝ)) *
        (Real.log (X : ℝ) / Real.log (2 * (X : ℝ))) -
          Real.log (X : ℝ) / (X : ℝ)) atTop (𝓝 1) := by
  have hratio : Tendsto (fun X : ℕ => Real.log (X : ℝ) / Real.log (2 * (X : ℝ)))
      atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using tendsto_log_two_ratio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have h := ((tendsto_theta_difference eta heta).mul hratio).sub tendsto_log_nat_div_nat
  simpa using h

/-- Any fixed proportion less than one occurs eventually. -/
theorem eventually_candidates_ge (eta c : ℝ) (heta : 0 < eta) (hc : c < 1) :
    ∀ᶠ X : ℕ in atTop,
      c * (X : ℝ) / Real.log (X : ℝ) ≤
        ((candidates X (window eta X)).card : ℝ) := by
  have hF := (tendsto_candidate_lower eta heta).eventually (Ioi_mem_nhds hc)
  have hH := (eventually_window_le_fraction eta heta)
  filter_upwards [hF, hH, eventually_ge_atTop 2] with X hF hH hX
  let H := window eta X
  let L : ℝ := Real.log (X : ℝ)
  let L2 : ℝ := Real.log (2 * (X : ℝ))
  let x : ℝ := X
  let Q : ℝ := (candidates X H).card
  let P : ℝ := (intervalPrimes X H).card
  let D : ℝ := Chebyshev.theta (2 * (X : ℝ)) - Chebyshev.theta ((X + H : ℕ) : ℝ)
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < X by omega)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hL2 : 0 < L2 := Real.log_pos (by nlinarith)
  have hHle : H ≤ X := by dsimp [H] at *; omega
  have hcard : P ≤ Q + 1 := by
    dsimp [P, Q]
    exact_mod_cast intervalPrimes_card_le_candidates_add_one hHle
  have htheta : D ≤ P * L2 := theta_sub_le_interval_card X H hHle (by omega)
  have htheta' : D ≤ (Q + 1) * L2 := htheta.trans
    (mul_le_mul_of_nonneg_right hcard hL2.le)
  have hratio : D / x * (L / L2) ≤ (Q + 1) * (L / x) := by
    have hm := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htheta' hx.le)
      (div_nonneg hL.le hL2.le)
    calc
      _ ≤ ((Q + 1) * L2 / x) * (L / L2) := hm
      _ = (Q + 1) * (L / x) := by field_simp
  have hcomp : D / x * (L / L2) - L / x ≤ Q * L / x := by
    have heq : (Q + 1) * (L / x) - L / x = Q * L / x := by ring
    linarith
  change c < D / x * (L / L2) - L / x at hF
  have hQ : c ≤ Q * L / x := (lt_of_lt_of_le hF hcomp).le
  have hm : c * x ≤ Q * L := (le_div_iff₀ hx).1 hQ
  change c * x / L ≤ Q
  exact (div_le_iff₀ hL).2 hm

#print axioms tendsto_theta_difference
#print axioms tendsto_candidate_lower
#print axioms eventually_candidates_ge
end PositiveGap.SharpSupply

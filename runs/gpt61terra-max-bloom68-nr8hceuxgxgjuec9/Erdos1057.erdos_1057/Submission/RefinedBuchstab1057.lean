import Submission.BuchstabMargin1057

/-!
# Sharper conditional rough-composite numerical margin

This file checks a Padé logarithm bound, a rational integral, and upper
comparisons for a function satisfying explicit Buchstab recurrence and
integrability hypotheses.  It also checks a strict lower-sieve scalar and
the resulting 34% conditional margin.  It does not formalize Buchstab's
rough-number asymptotic, smooth-number distribution, the linear sieve, the
hypothesized composite decorrelation, or the Carmichael counting conjecture.
Neither this file nor its import depends on `Submission.Spec`.
-/

open scoped Interval
open Set MeasureTheory intervalIntegral

namespace RefinedBuchstab1057

/-- A Padé upper bound, valid on the nonnegative half-line. -/
theorem log_rational_upper {s : ℝ} (hs : 0 ≤ s) :
    Real.log (1+s) ≤ s*(s+6)/(4*s+6) := by
  let F : ℝ → ℝ := fun t => t*(t+6)/(4*t+6) - Real.log (1+t)
  have hdiff : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (u^3/((1+u)*(2*u+3)^2)) u := by
    intro u hu
    have hu0 : 0 ≤ u := hu
    have hA : (4*u+6:ℝ) ≠ 0 := by linarith
    have hB : (1+u:ℝ) ≠ 0 := by linarith
    have hC : (2*u+3:ℝ) ≠ 0 := by linarith
    have hnum : HasDerivAt (fun t : ℝ => t*(t+6)) (2*u+6) u := by
      have H := (hasDerivAt_id u).mul ((hasDerivAt_id u).add (hasDerivAt_const u (6:ℝ)))
      convert H using 1 <;> try rfl
      all_goals simp only [id_eq, Pi.add_apply, add_zero]
      all_goals ring
    have hden : HasDerivAt (fun t : ℝ => 4*t+6) 4 u := by
      have H := ((hasDerivAt_id u).const_mul (4:ℝ)).add (hasDerivAt_const u (6:ℝ))
      convert H using 1 <;> try rfl
      all_goals simp
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1+t)) ((1+u)⁻¹) u := by
      simpa only [zero_add, mul_one, Function.comp_def] using
        (Real.hasDerivAt_log hB).comp u
          ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u))
    have H := (hnum.div hden hA).sub hlog
    convert H using 1 <;> try rfl
    all_goals field_simp [hA,hB,hC]
    all_goals ring
  have hmono : MonotoneOn F (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · intro u hu
      exact (hdiff u hu).continuousAt.continuousWithinAt
    · intro u hu
      have hu0 : u ∈ Set.Ici (0 : ℝ) := interior_subset hu
      exact (hdiff u hu0).hasDerivWithinAt
    · intro u hu
      have hu0 : u ∈ Set.Ici (0 : ℝ) := interior_subset hu
      have hv : 0 ≤ u := hu0
      exact div_nonneg (pow_nonneg hv _) (by positivity)
  have H := hmono (by simp) (by simpa using hs) hs
  simpa [F] using H

noncomputable def ratUpper (t : ℝ) : ℝ :=
  (1+(t-2)*(t+4)/(4*t-2))/t

noncomputable def ratPrimitive (t : ℝ) : ℝ :=
  t/4 + 5*Real.log t - (27:ℝ)/8 * Real.log (t-1/2)

lemma rat_deriv (t : ℝ) (h2 : 2 ≤ t) (_h3 : t ≤ 3) :
    HasDerivAt ratPrimitive (ratUpper t) t := by
  have ht : t ≠ 0 := by linarith
  have hA : (t-1/2:ℝ) ≠ 0 := by linarith
  have hB : (4*t-2:ℝ) ≠ 0 := by linarith
  have hC : (2*t-1:ℝ) ≠ 0 := by linarith
  have hC' : (-1+2*t:ℝ) ≠ 0 := by linarith
  have hB' : (-2+4*t:ℝ) ≠ 0 := by linarith
  have hC'' : (-1+t*2:ℝ) ≠ 0 := by linarith
  have hB'' : (-2+t*4:ℝ) ≠ 0 := by linarith
  have hdecomp : ratUpper t = (1:ℝ)/4 + 5*t⁻¹ - ((27:ℝ)/8)*(t-1/2)⁻¹ := by
    dsimp [ratUpper]
    field_simp [ht,hA,hB,hC,hC',hB',hC'',hB'']
    ring_nf
    field_simp [ht,hA,hB,hC,hC',hB',hC'',hB'']
    ring
  rw [hdecomp]
  have hlogt := Real.hasDerivAt_log ht
  have hlogt2 : HasDerivAt (fun s : ℝ => Real.log (s-1/2)) ((t-1/2)⁻¹) t := by
    have H := (Real.hasDerivAt_log hA).comp t ((hasDerivAt_id t).sub (hasDerivAt_const t (1/2:ℝ)))
    simpa [Function.comp_def] using H
  have hlin := (hasDerivAt_id t).div_const (4:ℝ)
  have H := (hlin.add (hlogt.const_mul (5:ℝ))).sub (hlogt2.const_mul ((27:ℝ)/8))
  convert H using 1 <;> try rfl

lemma rat_integrable : IntervalIntegrable ratUpper volume 2 3 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (2:ℝ) ≤ 3)]
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have ht1 : (4*t-2:ℝ) ≠ 0 := by linarith [ht.1]
  apply ContinuousAt.continuousWithinAt
  unfold ratUpper
  fun_prop (disch := first | assumption | positivity)

lemma rat_integral :
    (∫ t in (2:ℝ)..3, ratUpper t) =
      (1:ℝ)/4 + 5*Real.log (3/2) - (27:ℝ)/8*Real.log (5/3) := by
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := ratPrimitive) (f' := ratUpper) (a := (2:ℝ)) (b := 3)
    (by intro t ht; rw [Set.uIcc_of_le (by norm_num : (2:ℝ) ≤ 3)] at ht
        exact rat_deriv t ht.1 ht.2) rat_integrable
  rw [H]
  have h32 : Real.log ((3:ℝ)/2) = Real.log 3 - Real.log 2 := by
    exact Real.log_div (by norm_num) (by norm_num)
  have h53 : Real.log ((5:ℝ)/3) = Real.log ((5:ℝ)/2) - Real.log ((3:ℝ)/2) := by
    have := Real.log_div (by norm_num : ((5:ℝ)/2) ≠ 0) (by norm_num : ((3:ℝ)/2) ≠ 0)
    norm_num at this
    exact this
  norm_num [ratPrimitive, h32, h53]
  ring

lemma base_integral_rational_upper :
    (1:ℝ)/4 + 5*Real.log (3/2) - (27:ℝ)/8*Real.log (5/3)
    ≤ (5533:ℝ)/10000 := by
  have hU := Real.log_div_le_sum_range_add (x := (1:ℝ)/5)
    (by norm_num) (by norm_num) 5
  have hL := Real.sum_range_le_log_div (x := (1:ℝ)/4)
    (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at hU hL
  linarith

lemma log_two_upper : Real.log (2:ℝ) ≤ (69316:ℝ)/100000 := by
  have H := Real.log_div_le_sum_range_add (x := (1:ℝ)/3)
    (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at H
  linarith

lemma log_four_thirds_lower : (2:ℝ)/7 ≤ Real.log (4/3) := by
  have H := Real.sum_range_le_log_div (x := (1:ℝ)/7)
    (by norm_num) (by norm_num) 1
  norm_num [Finset.sum_range_succ] at H
  linarith

lemma log_twentyone_sixteen_lower : (10:ℝ)/37 ≤ Real.log (21/16) := by
  have H := Real.sum_range_le_log_div (x := (5:ℝ)/37)
    (by norm_num) (by norm_num) 1
  norm_num [Finset.sum_range_succ] at H
  linarith

lemma sieve_scalar_sharper :
    (337:ℝ)/100 < (2/((599:ℝ)/1000))*Real.log ((439:ℝ)/160) := by
  have H := Real.sum_range_le_log_div (x := (279:ℝ)/599)
    (by norm_num) (by norm_num) 7
  norm_num [Finset.sum_range_succ] at H
  norm_num
  linarith

noncomputable def B : ℝ := (71:ℝ)/125
noncomputable def U : ℝ := (69316:ℝ)/100000
noncomputable def I : ℝ := (5533:ℝ)/10000
noncomputable def D1 : ℝ := 3*B-1-U
noncomputable def D2 : ℝ := 4*B-1-U-I

lemma base_integral_bound (ω : ℝ → ℝ)
    (hbase : ∀ u, 2 ≤ u → u ≤ 3 → u * ω u = 1 + Real.log (u-1))
    (hint : ∀ u, 3 ≤ u → IntervalIntegrable ω volume 2 (u-1)) :
    (∫ t in (2:ℝ)..3, ω t) ≤ I := by
  have hint23 : IntervalIntegrable ω volume 2 3 := by
    have H := hint 4 (by norm_num)
    norm_num at H
    exact H
  have hcomp : (∫ t in (2:ℝ)..3, ω t) ≤ (∫ t in (2:ℝ)..3, ratUpper t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hint23 rat_integrable
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have htne : t ≠ 0 := ne_of_gt ht0
    have hlog := log_rational_upper (s := t-2) (by linarith [ht.1])
    have hA : 1+(t-2) = t-1 := by ring
    have hB : (t-2)+6 = t+4 := by ring
    have hC : 4*(t-2)+6 = 4*t-2 := by ring
    rw [hA,hB,hC] at hlog
    have hf : ω t = (1+Real.log (t-1))/t := by
      apply (eq_div_iff htne).2
      have H := hbase t ht.1 ht.2
      nlinarith
    rw [hf]
    dsimp [ratUpper]
    apply div_le_div_of_nonneg_right _ ht0.le
    linarith
  calc
    _ ≤ ∫ t in (2:ℝ)..3, ratUpper t := hcomp
    _ = (1:ℝ)/4 + 5*Real.log (3/2) - (27:ℝ)/8*Real.log (5/3) := rat_integral
    _ ≤ I := by simpa [I] using base_integral_rational_upper

lemma envelope_one (ω : ℝ → ℝ)
    (hbase : ∀ u, 2 ≤ u → u ≤ 3 → u * ω u = 1 + Real.log (u-1))
    (hint : ∀ u, 3 ≤ u → IntervalIntegrable ω volume 2 (u-1))
    (hrec : ∀ u, 3 ≤ u → u * ω u =
      1 + Real.log 2 + ∫ t in (2:ℝ)..u-1, ω t)
    {u : ℝ} (h3 : 3 ≤ u) (h7 : u ≤ 7) : ω u ≤ B - D1/u := by
  have hp : 0 < u := by linarith
  have hu2 : (2:ℝ) ≤ u-1 := by linarith
  have hpoint : ∀ t ∈ Set.Icc (2:ℝ) (u-1), ω t ≤ B := by
    intro t ht
    dsimp [B]
    exact BuchstabMargin1057.interval_bound ω hbase hint hrec 4 t ht.1 (by norm_num; linarith [ht.2])
  have hI := intervalIntegral.integral_mono_on hu2 (hint u h3)
    (intervalIntegrable_const) hpoint
  have hconst : (∫ _t in (2:ℝ)..u-1, B) = B*(u-3) := by simp; ring
  rw [hconst] at hI
  have hR := hrec u h3
  have hL := log_two_upper
  have hmul : u*ω u ≤ B*u-D1 := by dsimp [D1,U] at *; linarith
  have hdiv : ω u ≤ (B*u-D1)/u := (le_div_iff₀ hp).2 (by nlinarith)
  calc
    _ ≤ (B*u-D1)/u := hdiv
    _ = B-D1/u := by field_simp

lemma envelope_two (ω : ℝ → ℝ)
    (hbase : ∀ u, 2 ≤ u → u ≤ 3 → u * ω u = 1 + Real.log (u-1))
    (hint : ∀ u, 3 ≤ u → IntervalIntegrable ω volume 2 (u-1))
    (hrec : ∀ u, 3 ≤ u → u * ω u =
      1 + Real.log 2 + ∫ t in (2:ℝ)..u-1, ω t)
    {u : ℝ} (h4 : 4 ≤ u) (h7 : u ≤ 7) : ω u ≤ B - D2/u := by
  have h3 : 3 ≤ u := by linarith
  have hp : 0 < u := by linarith
  have hi23 : IntervalIntegrable ω volume 2 3 := by
    have H := hint 4 (by norm_num)
    norm_num at H
    exact H
  have hi2u := hint u h3
  have hi3u : IntervalIntegrable ω volume 3 (u-1) := hi23.symm.trans hi2u
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi23 hi3u
  have hpoint : ∀ t ∈ Set.Icc (3:ℝ) (u-1), ω t ≤ B := by
    intro t ht
    dsimp [B]
    exact BuchstabMargin1057.interval_bound ω hbase hint hrec 4 t (by linarith [ht.1]) (by norm_num; linarith [ht.2])
  have hI := intervalIntegral.integral_mono_on (by linarith : (3:ℝ) ≤ u-1)
    hi3u intervalIntegrable_const hpoint
  have hconst : (∫ _t in (3:ℝ)..u-1, B) = B*(u-4) := by simp; ring
  rw [hconst] at hI
  have hbaseI := base_integral_bound ω hbase hint
  have hR := hrec u h3
  have hL := log_two_upper
  have hmul : u*ω u ≤ B*u-D2 := by dsimp [D2,U] at *; linarith
  have hdiv : ω u ≤ (B*u-D2)/u := (le_div_iff₀ hp).2 (by nlinarith)
  calc
    _ ≤ (B*u-D2)/u := hdiv
    _ = B-D2/u := by field_simp

lemma envelope_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (D : ℝ) :
    (∫ t in a..b, B-D/t) = (b-a)*B - D*Real.log (b/a) := by
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (continuousAt_inv₀ ht0).continuousWithinAt
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul D),
      intervalIntegral.integral_const_mul,
      integral_inv_of_pos ha (by linarith)]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring_nf

lemma refined_rough_composite_bound (ω : ℝ → ℝ)
    (hbase : ∀ u, 2 ≤ u → u ≤ 3 → u * ω u = 1 + Real.log (u-1))
    (hint : ∀ u, 3 ≤ u → IntervalIntegrable ω volume 2 (u-1))
    (hrec : ∀ u, 3 ≤ u → u * ω u =
      1 + Real.log 2 + ∫ t in (2:ℝ)..u-1, ω t) :
    ((25:ℝ)/4)*ω (25/4)-1 ≤ (5029:ℝ)/2000 := by
  have hi23 : IntervalIntegrable ω volume 2 3 := by
    have H := hint 4 (by norm_num)
    norm_num at H
    exact H
  have hi24 : IntervalIntegrable ω volume 2 4 := by
    have H := hint 5 (by norm_num)
    norm_num at H
    exact H
  have hi25 : IntervalIntegrable ω volume 2 (21/4) := by
    have H := hint (25/4) (by norm_num)
    norm_num at H
    exact H
  have hi34 : IntervalIntegrable ω volume 3 4 := hi23.symm.trans hi24
  have hi4a : IntervalIntegrable ω volume 4 (21/4) := hi24.symm.trans hi25
  have hs1 := intervalIntegral.integral_add_adjacent_intervals hi23 hi34
  have hs2 := intervalIntegral.integral_add_adjacent_intervals hi24 hi4a
  have hj34 : IntervalIntegrable (fun t : ℝ => B-D1/t) volume 3 4 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (3:ℝ) ≤ 4)]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt
    fun_prop
  have hj4a : IntervalIntegrable (fun t : ℝ => B-D2/t) volume 4 (21/4) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (4:ℝ) ≤ 21/4)]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt
    fun_prop
  have h34 := intervalIntegral.integral_mono_on (by norm_num : (3:ℝ) ≤ 4) hi34 hj34
    (by intro t ht; exact envelope_one ω hbase hint hrec ht.1 (by linarith [ht.2]))
  have h4a := intervalIntegral.integral_mono_on (by norm_num : (4:ℝ) ≤ 21/4) hi4a hj4a
    (by intro t ht; exact envelope_two ω hbase hint hrec ht.1 (by linarith [ht.2]))
  rw [envelope_integral (by norm_num) (by norm_num)] at h34 h4a
  norm_num at h34 h4a
  have hbaseI := base_integral_bound ω hbase hint
  have hL := log_two_upper
  have h43 := log_four_thirds_lower
  have h2116 := log_twentyone_sixteen_lower
  have hR := hrec (25/4) (by norm_num)
  norm_num at hR
  dsimp [B,U,I,D1,D2] at *
  norm_num at *
  linarith

lemma improved_sieve_slack :
    (337:ℚ)/100-(67/50)*(5029/2000) = 57/100000 := by norm_num

/-- A finite algebraic implication only: the two input inequalities,
including any analytic error term, are hypotheses. -/
theorem conditional_count_slack (ρ total composites err : ℝ)
    (hlo : (337:ℝ)/100 * ρ ≤ total)
    (hup : composites ≤ (67:ℝ)/50 * ρ * ((5029:ℝ)/2000 + err)) :
    (57:ℝ)/100000 * ρ - (67:ℝ)/50 * ρ * err ≤ total - composites := by
  nlinarith

#print axioms log_rational_upper
#print axioms rat_integral
#print axioms base_integral_rational_upper
#print axioms base_integral_bound
#print axioms envelope_one
#print axioms envelope_two
#print axioms refined_rough_composite_bound
#print axioms sieve_scalar_sharper
#print axioms improved_sieve_slack
#print axioms conditional_count_slack
end RefinedBuchstab1057

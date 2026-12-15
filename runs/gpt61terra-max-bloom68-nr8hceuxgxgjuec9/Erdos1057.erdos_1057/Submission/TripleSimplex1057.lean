import Mathlib

/-!
# Kernel-checked elementary integral for a rough-composite sieve bound

This file imports Mathlib alone. It verifies the displayed one-variable
logarithmic integral and rational numerical margin in the accompanying
research note; it does **not** formalize the prime number theorem, simplex
asymptotics, the smooth-number sieve, the required decorrelation, or the
Carmichael counting conjecture.
-/

open scoped Interval BigOperators
open Set MeasureTheory intervalIntegral

namespace TripleSimplex1057

theorem log_one_add_atanh_upper {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤
      2 * ((u / (2 + u)) + (u / (2 + u))^3/3 +
        (u / (2 + u))^5/5 + (u / (2 + u))^7 /
          (1 - (u / (2 + u))^2)) := by
  let v : ℝ := u / (2 + u)
  have hden : 0 < 2 + u := by linarith
  have hv0 : 0 ≤ v := div_nonneg hu hden.le
  have hv1 : v < 1 := (div_lt_one hden).2 (by linarith)
  have H := Real.log_div_le_sum_range_add hv0 hv1 3
  have hratio : (1 + v) / (1 - v) = 1 + u := by
    dsimp [v]
    have hdu : (2 + u : ℝ) ≠ 0 := ne_of_gt hden
    have hu1 : (1 + u : ℝ) ≠ 0 := by linarith
    field_simp
    <;> ring
  rw [hratio] at H
  norm_num [Finset.sum_range_succ] at H
  dsimp [v] at H
  linarith


noncomputable def triplePrimitive (v : ℝ) : ℝ :=
    (8 : ℝ)/75*v^5 + (2 : ℝ)/25*v^4 + (716 : ℝ)/3375*v^3 +
      (358 : ℝ)/1875*v^2 + (716 : ℝ)/3125*v -
      (60941 : ℝ)/125000 * Real.log (3-5*v) -
      (5 : ℝ)/24 * Real.log (1+v) + (5 : ℝ)/6 * Real.log (1-v)

noncomputable def tripleDecomp (v : ℝ) : ℝ :=
    (8 : ℝ)*v^4/15 + (8 : ℝ)*v^3/25 + 716*v^2/1125 + 716*v/1875 + 716/3125 +
      60941/(25000*(3-5*v)) - 5/(24*(v+1)) - 5/(6*(1-v))

theorem triple_deriv (v : ℝ) (hv0 : 0 ≤ v) (hv2 : v ≤ 1/2) :
    HasDerivAt triplePrimitive (tripleDecomp v) v := by
  have hA : (3-5*v : ℝ) ≠ 0 := by linarith
  have hB : (1+v : ℝ) ≠ 0 := by linarith
  have hC : (1-v : ℝ) ≠ 0 := by linarith
  have hA' : (3-v*5 : ℝ) ≠ 0 := by linarith
  have hA0 : HasDerivAt (fun x : ℝ => 3-5*x) (-5) v := by
    have H := (hasDerivAt_const v (3:ℝ)).sub ((hasDerivAt_const v (5:ℝ)).mul (hasDerivAt_id v))
    convert H using 1 <;> try rfl
    all_goals simp
  have hB0 : HasDerivAt (fun x : ℝ => 1+x) 1 v := by
    have H := (hasDerivAt_const v (1:ℝ)).add (hasDerivAt_id v)
    convert H using 1 <;> try rfl
    all_goals simp
  have hC0 : HasDerivAt (fun x : ℝ => 1-x) (-1) v := by
    have H := (hasDerivAt_const v (1:ℝ)).sub (hasDerivAt_id v)
    convert H using 1 <;> try rfl
    all_goals simp
  have hlogA := (Real.hasDerivAt_log hA).comp v hA0
  have hlogB := (Real.hasDerivAt_log hB).comp v hB0
  have hlogC := (Real.hasDerivAt_log hC).comp v hC0
  have hp5 := ((hasDerivAt_id v).pow 5).const_mul ((8:ℝ)/75)
  have hp4 := ((hasDerivAt_id v).pow 4).const_mul ((2:ℝ)/25)
  have hp3 := ((hasDerivAt_id v).pow 3).const_mul ((716:ℝ)/3375)
  have hp2 := ((hasDerivAt_id v).pow 2).const_mul ((358:ℝ)/1875)
  have hp1 := (hasDerivAt_id v).const_mul ((716:ℝ)/3125)
  have hpoly := ((((hp5.add hp4).add hp3).add hp2).add hp1)
  have H := ((hpoly.sub (hlogA.const_mul ((60941:ℝ)/125000))).sub
      (hlogB.const_mul ((5:ℝ)/24))).add (hlogC.const_mul ((5:ℝ)/6))
  convert H using 1 <;> try rfl
  all_goals simp only [tripleDecomp, id_eq, Nat.cast_ofNat]
  all_goals field_simp [hA, hA', hB, hC]
  all_goals ring

/-- Algebraic partial-fraction identity for the unweighted triple integral. -/
theorem triple_integrand_decomposition {v : ℝ} (hv0 : 0 ≤ v) (hv2 : v ≤ 1 / 2) :
    ((10 : ℝ) / 3) *
       (v + v^3/3 + v^5/5 + v^7/(1-v^2)) / (3-5*v) =
      8*v^4/15 + 8*v^3/25 + 716*v^2/1125 + 716*v/1875 + 716/3125 +
      60941/(25000*(3-5*v)) - 5/(24*(v+1)) - 5/(6*(1-v)) := by
  have h0 : (1-v^2 : ℝ) ≠ 0 := by nlinarith
  have h1 : (3-5*v : ℝ) ≠ 0 := by linarith
  have h2 : (5*v-3 : ℝ) ≠ 0 := by linarith
  have h3 : (v+1 : ℝ) ≠ 0 := by linarith
  have h4 : (v-1 : ℝ) ≠ 0 := by linarith
  have h5 : (1-v : ℝ) ≠ 0 := by linarith
  have h1' : (3-v*5 : ℝ) ≠ 0 := by linarith
  have h2' : (-3+v*5 : ℝ) ≠ 0 := by linarith
  field_simp [h0,h1,h2,h3,h4,h5,h1',h2']
  <;> field_simp [h0,h1,h2,h3,h4,h5,h1',h2']
  <;> ring


theorem triple_integrable :
    IntervalIntegrable tripleDecomp volume 0 (1/2) := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
  intro v hv
  have hA : (3-5*v : ℝ) ≠ 0 := by simp only [Set.mem_Icc] at hv; linarith
  have hB : (1+v : ℝ) ≠ 0 := by simp only [Set.mem_Icc] at hv; linarith
  have hC : (1-v : ℝ) ≠ 0 := by simp only [Set.mem_Icc] at hv; linarith
  have hD : (v+1 : ℝ) ≠ 0 := by simp only [Set.mem_Icc] at hv; linarith
  apply ContinuousAt.continuousWithinAt
  unfold tripleDecomp
  fun_prop (disch := first | assumption | positivity)

theorem triple_eval :
    (∫ v in (0:ℝ)..1/2, tripleDecomp v) =
      (133073:ℝ)/675000 + (52349:ℝ)/187500 * Real.log 3 -
        (2148:ℝ)/15625 * Real.log 2 := by
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := triplePrimitive) (f' := tripleDecomp) (a := (0:ℝ)) (b := 1/2)
    (by intro v hv; rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hv
        exact triple_deriv v hv.1 hv.2) triple_integrable
  rw [H]
  have hhalf : Real.log ((1:ℝ)/2) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  have hthreehalf : Real.log ((3:ℝ)/2) = Real.log 3 - Real.log 2 := by
    exact Real.log_div (by norm_num) (by norm_num)
  norm_num [triplePrimitive, hhalf, hthreehalf]
  <;> ring

noncomputable def tripleUpper (v : ℝ) : ℝ :=
    ((10:ℝ)/3)*(v + v^3/3 + v^5/5 + v^7/(1-v^2))/(3-5*v)

noncomputable def tripleLog (v : ℝ) : ℝ :=
    ((5:ℝ)/3)*Real.log ((1+v)/(1-v))/(3-5*v)

theorem triple_upper_integrable :
    IntervalIntegrable tripleUpper volume 0 (1/2) := by
  apply triple_integrable.congr
  intro v hv
  rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hv
  have hv0 : 0 ≤ v := by linarith [hv.1]
  have hv2 : v ≤ 1/2 := by linarith [hv.2]
  dsimp [tripleDecomp, tripleUpper]
  exact (triple_integrand_decomposition hv0 hv2).symm

theorem triple_log_integrable :
    IntervalIntegrable tripleLog volume 0 (1/2) := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
  intro v hv
  have hv0 := hv.1
  have hv2 := hv.2
  have hA : (3-5*v : ℝ) ≠ 0 := by linarith
  have hB : (1+v : ℝ) ≠ 0 := by linarith
  have hC : (1-v : ℝ) ≠ 0 := by linarith
  have hrat : ((1+v)/(1-v) : ℝ) ≠ 0 := div_ne_zero hB hC
  apply ContinuousAt.continuousWithinAt
  unfold tripleLog
  fun_prop (disch := first | assumption | positivity)

theorem triple_integral_upper :
    (∫ v in (0:ℝ)..1/2, tripleLog v) ≤
      (133073:ℝ)/675000 + (52349:ℝ)/187500 * Real.log 3 -
        (2148:ℝ)/15625 * Real.log 2 := by
  have H : (∫ v in (0:ℝ)..1/2, tripleLog v) ≤
      (∫ v in (0:ℝ)..1/2, tripleUpper v) := by
    apply intervalIntegral.integral_mono_on (by norm_num) triple_log_integrable triple_upper_integrable
    intro v hv
    have hv0 := hv.1
    have hv2 := hv.2
    have hv1 : v < 1 := by linarith
    have hden : 0 ≤ (3 - 5*v : ℝ) := by linarith
    have H := Real.log_div_le_sum_range_add hv0 hv1 3
    norm_num [Finset.sum_range_succ] at H
    dsimp [tripleLog, tripleUpper]
    apply div_le_div_of_nonneg_right _ hden
    linarith
  calc
    _ ≤ ∫ v in (0:ℝ)..1/2, tripleUpper v := H
    _ = ∫ v in (0:ℝ)..1/2, tripleDecomp v := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hv
      dsimp [tripleUpper, tripleDecomp]
      exact triple_integrand_decomposition hv.1 hv.2
    _ = _ := triple_eval


noncomputable def tripleTransform (v : ℝ) : ℝ := (3-5*v)/(5*(1-v))
noncomputable def tripleTransformDeriv (v : ℝ) : ℝ := -2/(5*(1-v)^2)
noncomputable def tripleOriginal (t : ℝ) : ℝ := Real.log (4-5*t)/(3*t*(1-t))

theorem triple_transform_deriv (v : ℝ) (_hv0 : 0 ≤ v) (hv2 : v ≤ 1/2) :
    HasDerivAt tripleTransform (tripleTransformDeriv v) v := by
  have hC : (1-v : ℝ) ≠ 0 := by linarith
  have hD : (5*(1-v) : ℝ) ≠ 0 := by positivity
  have hnum : HasDerivAt (fun x : ℝ => 3-5*x) (-5) v := by
    have H := (hasDerivAt_const v (3:ℝ)).sub ((hasDerivAt_const v (5:ℝ)).mul (hasDerivAt_id v))
    convert H using 1 <;> try rfl
    all_goals simp
  have hden : HasDerivAt (fun x : ℝ => 5*(1-x)) (-5) v := by
    have H := (hasDerivAt_const v (5:ℝ)).mul ((hasDerivAt_const v (1:ℝ)).sub (hasDerivAt_id v))
    convert H using 1 <;> try rfl
    all_goals simp
  have H := hnum.div hden hD
  convert H using 1 <;> try rfl
  all_goals simp only [tripleTransformDeriv]
  all_goals field_simp [hC, hD]
  all_goals ring

theorem triple_transform_range (v : ℝ) (hv0 : 0 ≤ v) (hv2 : v ≤ 1/2) :
    (1:ℝ)/5 ≤ tripleTransform v ∧ tripleTransform v ≤ 3/5 := by
  have hden : 0 < (5*(1-v) : ℝ) := by linarith
  dsimp [tripleTransform]
  constructor
  · apply (le_div_iff₀ hden).2
    nlinarith
  · apply (div_le_iff₀ hden).2
    nlinarith

theorem triple_original_continuous : ContinuousOn tripleOriginal (Icc (1/5:ℝ) (3/5)) := by
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h1 : (4-5*t:ℝ) ≠ 0 := by linarith
  have h2 : (t:ℝ) ≠ 0 := by linarith
  have h3 : (1-t:ℝ) ≠ 0 := by linarith
  apply ContinuousAt.continuousWithinAt
  unfold tripleOriginal
  fun_prop (disch := first | assumption | positivity)

theorem triple_transform_deriv_continuous :
    ContinuousOn tripleTransformDeriv (Icc (0:ℝ) (1/2)) := by
  intro v hv
  have hv0 := hv.1
  have hv2 := hv.2
  have hC : (1-v:ℝ) ≠ 0 := by linarith
  apply ContinuousAt.continuousWithinAt
  unfold tripleTransformDeriv
  fun_prop (disch := first | assumption | positivity)

theorem triple_transform_product (v : ℝ) (hv0 : 0 ≤ v) (hv2 : v ≤ 1/2) :
    tripleOriginal (tripleTransform v) * tripleTransformDeriv v = -tripleLog v := by
  have hC : (1-v : ℝ) ≠ 0 := by linarith
  have hD : (5*(1-v) : ℝ) ≠ 0 := by positivity
  have hE : (3-5*v : ℝ) ≠ 0 := by linarith
  have hE' : (3-v*5 : ℝ) ≠ 0 := by linarith
  have hF : (6-v*10 : ℝ) ≠ 0 := by linarith
  have hT : tripleTransform v ≠ 0 := by
    have H := (triple_transform_range v hv0 hv2).1
    linarith
  have hU : 1 - tripleTransform v ≠ 0 := by
    have H := (triple_transform_range v hv0 hv2).2
    linarith
  have hlog : (4-5*tripleTransform v : ℝ) = (1+v)/(1-v) := by
    dsimp [tripleTransform]
    field_simp [hC,hD]
    ring
  dsimp [tripleOriginal]
  rw [hlog]
  dsimp [tripleTransformDeriv, tripleLog, tripleTransform] at *
  field_simp [hC,hD,hE,hE',hF] <;> ring

theorem triple_change_of_variables :
    (∫ t in (1:ℝ)/5..3/5, tripleOriginal t) =
      (∫ v in (0:ℝ)..1/2, tripleLog v) := by
  have hf : ∀ v ∈ Set.uIcc (0:ℝ) (1/2),
      HasDerivAt tripleTransform (tripleTransformDeriv v) v := by
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hv
    exact triple_transform_deriv v hv.1 hv.2
  have hfd : ContinuousOn tripleTransformDeriv (Set.uIcc (0:ℝ) (1/2)) := by
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    exact triple_transform_deriv_continuous
  have hgc : ContinuousOn tripleOriginal (tripleTransform '' Set.uIcc (0:ℝ) (1/2)) := by
    apply triple_original_continuous.mono
    intro t ht
    obtain ⟨v,hv,rfl⟩ := ht
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hv
    exact triple_transform_range v hv.1 hv.2
  have H := intervalIntegral.integral_comp_mul_deriv' hf hfd hgc
  have heval0 : tripleTransform 0 = (3:ℝ)/5 := by norm_num [tripleTransform]
  have heval1 : tripleTransform (1/2) = (1:ℝ)/5 := by norm_num [tripleTransform]
  rw [heval0, heval1] at H
  rw [intervalIntegral.integral_symm (f := tripleOriginal) ((1:ℝ)/5) (3/5)] at H
  have hlhs : (∫ v in (0:ℝ)..1/2,
      (tripleOriginal ∘ tripleTransform) v * tripleTransformDeriv v) =
      -(∫ v in (0:ℝ)..1/2, tripleLog v) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hv
    exact triple_transform_product v hv.1 hv.2
  rw [hlhs] at H
  linarith

theorem triple_original_integral_upper :
    (∫ t in (1:ℝ)/5..3/5, tripleOriginal t) ≤
      (133073:ℝ)/675000 + (52349:ℝ)/187500 * Real.log 3 -
        (2148:ℝ)/15625 * Real.log 2 := by
  rw [triple_change_of_variables]
  exact triple_integral_upper


/-- The scalar endpoint margin after bounding both logarithms by Mathlib's
    atanh-series remainder estimate. -/
theorem composite_endpoint_strong_margin :
    (314371 : ℝ) / 1350000 + (52349 : ℝ) / 187500 * Real.log 3 +
      (29102 : ℝ) / 15625 * Real.log 2 ≤ 11 / 6 := by
  have H2 := Real.log_div_le_sum_range_add (x := (1 : ℝ) / 3)
    (by norm_num) (by norm_num) 3
  have H3 := Real.log_div_le_sum_range_add (x := (1 : ℝ) / 2)
    (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at H2 H3
  linarith

/-- The one-dimensional part of the coarse composite coefficient, including
    the `1/1000` continuity allowance.  The argument that the composite
    counting function is bounded by this expression is not formalized here. -/
theorem composite_integral_margin :
    2 * Real.log 2 + (∫ t in (1:ℝ)/5..3/5, tripleOriginal t) +
      5/144 + 1/1000 ≤ 11/6 := by
  have H1 := triple_original_integral_upper
  have H2 := composite_endpoint_strong_margin
  linarith

/-- The numerical slack in the conditional composite-decorrelation route. -/
theorem composite_sieve_slack :
    (23 : ℚ)/10 - ((5 : ℚ)/4) * ((11 : ℚ)/6) = 1/120 := by
  norm_num

#print axioms log_one_add_atanh_upper
#print axioms triple_integrand_decomposition
#print axioms composite_endpoint_strong_margin
#print axioms composite_integral_margin
#print axioms composite_sieve_slack

#print axioms triple_change_of_variables
#print axioms triple_original_integral_upper

#print axioms triple_deriv
#print axioms triple_integrable
#print axioms triple_eval
#print axioms triple_integral_upper

end TripleSimplex1057

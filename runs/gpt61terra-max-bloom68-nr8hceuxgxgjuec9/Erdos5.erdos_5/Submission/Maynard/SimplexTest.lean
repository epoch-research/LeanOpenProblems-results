import Submission.Maynard.ProductDensity

/-!
# A concrete high-dimensional simplex test

We combine the exact seven-step one-dimensional profile with the verified
product-probability estimate.  The unscaled test is the product of the
profiles, restricted to the simplex whose coordinate sum is at most `k`.
Its inner slices and total square mass are the integral quantities which
appear after scaling in Maynard's variational problem.

This module proves an explicit inequality between these integrals; it does
not evaluate the arithmetic sieve main terms or assert bounded prime gaps.
-/

open Set Finset MeasureTheory Filter
open scoped Topology BigOperators ENNReal

namespace Maynard.SimplexTest

open Maynard.VariationalStep Maynard.ProfileMeasure Maynard.ProductDensity

/-- Unscaled symmetric test on the positive simplex `∑ xᵢ ≤ k`.  The
one-dimensional factors themselves vanish off the positive half-line. -/
noncomputable def test (k : ℕ) (x : Fin k → ℝ) : ℝ :=
  if (∑ i, x i) ≤ (k : ℝ) then ∏ i, g (x i) else 0

/-- Unrestricted product of squared profile factors. -/
noncomputable def productSq (k : ℕ) (x : Fin k → ℝ) : ℝ :=
  ∏ i, g (x i) ^ 2

/-- Total square mass of the unscaled test. -/
noncomputable def I (k : ℕ) : ℝ := ∫ x : Fin k → ℝ, test k x ^ 2

/-- Integrating the first coordinate of the unscaled test. -/
noncomputable def slice (m : ℕ) (x : Fin m → ℝ) : ℝ :=
  ∫ t : ℝ, test (m + 1) (Fin.cons t x)

/-- The squared first-slice integral with `m` remaining coordinates. -/
noncomputable def J (m : ℕ) : ℝ := ∫ x : Fin m → ℝ, slice m x ^ 2

/-- Integral of the profile up to a variable cutoff. -/
noncomputable def truncated (a : ℝ) : ℝ :=
  ∫ t : ℝ, (Set.Iic a).indicator g t

theorem measurable_sum (k : ℕ) : Measurable (fun x : Fin k → ℝ => ∑ i, x i) := by
  exact Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)

theorem measurable_test (k : ℕ) : Measurable (test k) := by
  classical
  unfold test
  apply Measurable.ite
  · exact measurableSet_le (measurable_sum k) measurable_const
  · apply Finset.measurable_prod
    intro i hi
    exact measurable_g.comp (measurable_pi_apply i)
  · exact measurable_const

theorem productSq_nonneg (k : ℕ) (x : Fin k → ℝ) : 0 ≤ productSq k x := by
  unfold productSq
  exact Finset.prod_nonneg (fun i hi => sq_nonneg _)

theorem integrable_productSq (k : ℕ) : Integrable (productSq k) := by
  unfold productSq
  rw [MeasureTheory.volume_pi]
  exact Integrable.fintype_prod (fun _ : Fin k => integrable_g_sq)

theorem test_sq_le_productSq (k : ℕ) (x : Fin k → ℝ) :
    test k x ^ 2 ≤ productSq k x := by
  classical
  by_cases hx : (∑ i, x i) ≤ (k : ℝ)
  · simp only [test, hx, if_true, productSq, Finset.prod_pow]
    exact le_rfl
  · simpa [test, hx] using productSq_nonneg k x

theorem integrable_test_sq (k : ℕ) : Integrable (fun x : Fin k → ℝ => test k x ^ 2) := by
  apply (integrable_productSq k).mono' ((measurable_test k).pow_const 2).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact test_sq_le_productSq k x

theorem I_nonneg (k : ℕ) : 0 ≤ I k := by
  exact integral_nonneg (fun x => sq_nonneg _)

/-- The simplex mass is at most the unrestricted product mass. -/
theorem I_le (k : ℕ) : I k ≤ (127 / 320 : ℝ) ^ k := by
  have h := integral_mono (integrable_test_sq k) (integrable_productSq k)
    (fun x => test_sq_le_productSq k x)
  change I k ≤ ∫ x : Fin k → ℝ, ∏ i, g (x i) ^ 2 at h
  have heq : (∫ x : Fin k → ℝ, ∏ i, g (x i) ^ 2) = (127 / 320 : ℝ) ^ k := by
    calc
      _ = (∫ t : ℝ, g t ^ 2) ^ k := by
        simpa only [Fintype.card_fin] using
          (integral_fintype_prod_volume_eq_pow (ι := Fin k) (fun t : ℝ => g t ^ 2))
      _ = _ := by rw [integral_g_sq]
  exact h.trans_eq heq

theorem integrable_truncated_integrand (a : ℝ) : Integrable ((Set.Iic a).indicator g) :=
  integrable_g.indicator measurableSet_Iic

theorem truncated_nonneg (a : ℝ) : 0 ≤ truncated a := by
  apply integral_nonneg
  intro t
  by_cases ht : t ≤ a <;> simp [ht, g_nonneg]

theorem truncated_le (a : ℝ) : truncated a ≤ 7 / 5 := by
  have h := integral_mono (integrable_truncated_integrand a) integrable_g (fun t => by
    by_cases ht : t ≤ a
    · simp [ht]
    · simpa [ht] using g_nonneg t)
  change truncated a ≤ _ at h
  simpa [integral_g] using h

theorem truncated_full {a : ℝ} (ha : (127 / 5 : ℝ) ≤ a) : truncated a = 7 / 5 := by
  unfold truncated
  rw [integral_indicator measurableSet_Iic]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_g
  · intro t ht
    apply g_zero_of_not_mem
    intro hg
    apply ht
    exact le_trans hg.2 ha

theorem measurable_truncated : Measurable truncated := by
  classical
  have hs : MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hf : Measurable (fun z : ℝ × ℝ => if z.2 ≤ z.1 then g z.2 else 0) :=
    (measurable_g.comp measurable_snd).ite hs measurable_const
  have hi := (hf.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  convert hi using 1
  funext a
  simp only [truncated, Set.indicator_apply, Set.mem_Iic]

theorem slice_formula (m : ℕ) (x : Fin m → ℝ) :
    slice m x = truncated ((m + 1 : ℝ) - ∑ i, x i) * ∏ i, g (x i) := by
  classical
  unfold slice test truncated
  have hs (t : ℝ) : (∑ i : Fin (m + 1), Fin.cons t x i) = t + ∑ i, x i := by
    rw [Fin.sum_univ_succ]
    simp
  have hp (t : ℝ) : (∏ i : Fin (m + 1), g ((Fin.cons t x : Fin (m + 1) → ℝ) i)) =
      g t * ∏ i, g (x i) := by
    rw [Fin.prod_univ_succ]
    simp
  simp_rw [hs, hp]
  have hfun : (fun t : ℝ =>
      if t + ∑ i, x i ≤ (m + 1 : ℝ) then g t * ∏ i, g (x i) else 0) =
      fun t => ((Set.Iic ((m + 1 : ℝ) - ∑ i, x i)).indicator g t) * ∏ i, g (x i) := by
    funext t
    by_cases ht : t ≤ (m + 1 : ℝ) - ∑ i, x i
    · have ht' : t + ∑ i, x i ≤ (m + 1 : ℝ) := by linarith
      simp [ht, ht']
    · have ht' : ¬ t + ∑ i, x i ≤ (m + 1 : ℝ) := by linarith
      simp [ht, ht']
  simp only [Nat.cast_add, Nat.cast_one] at ⊢
  rw [hfun, integral_mul_const]


/-- The first-coordinate slice is a measurable function of the remaining
coordinates. -/
theorem measurable_slice (m : ℕ) : Measurable (slice m) := by
  have hprod : Measurable (fun x : Fin m → ℝ => ∏ i, g (x i)) := by
    apply Finset.measurable_prod
    intro i hi
    exact measurable_g.comp (measurable_pi_apply i)
  have hcut : Measurable (fun x : Fin m → ℝ =>
      truncated ((m + 1 : ℝ) - ∑ i, x i)) :=
    measurable_truncated.comp (measurable_const.sub (measurable_sum m))
  have heq : slice m = fun x =>
      truncated ((m + 1 : ℝ) - ∑ i, x i) * ∏ i, g (x i) := by
    funext x
    exact slice_formula m x
  rw [heq]
  exact hcut.mul hprod

/-- The square of every slice is dominated by the unrestricted product of
squared factors, times the square of the full one-dimensional integral. -/
theorem slice_sq_le (m : ℕ) (x : Fin m → ℝ) :
    slice m x ^ 2 ≤ (7 / 5 : ℝ) ^ 2 * productSq m x := by
  have hc : truncated ((m + 1 : ℝ) - ∑ i, x i) ^ 2 ≤ (7 / 5 : ℝ) ^ 2 :=
    (sq_le_sq₀ (truncated_nonneg _) (by norm_num)).2 (truncated_le _)
  have hp := mul_le_mul_of_nonneg_right hc (productSq_nonneg m x)
  simpa only [slice_formula, mul_pow, productSq, Finset.prod_pow] using hp

theorem integrable_slice_sq (m : ℕ) : Integrable (fun x : Fin m → ℝ => slice m x ^ 2) := by
  apply ((integrable_productSq m).const_mul ((7 / 5 : ℝ) ^ 2)).mono'
    ((measurable_slice m).pow_const 2).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact slice_sq_le m x

/-- Region on which the first-coordinate slice contains the entire
one-dimensional support. -/
def good : Set (Fin 9999 → ℝ) :=
  {x | (∑ i, x i) ≤ (10000 : ℝ) - 127 / 5}

theorem measurable_good : MeasurableSet good :=
  measurableSet_le (measurable_sum 9999) measurable_const

theorem slice_sq_on_good (x : Fin 9999 → ℝ) (hx : x ∈ good) :
    slice 9999 x ^ 2 = (7 / 5 : ℝ) ^ 2 * productSq 9999 x := by
  have hcut : (127 / 5 : ℝ) ≤ (10000 : ℝ) - ∑ i, x i := by
    change (∑ i, x i) ≤ (10000 : ℝ) - 127 / 5 at hx
    linarith
  rw [slice_formula]
  norm_num only [Nat.cast_ofNat]
  rw [truncated_full hcut, mul_pow]
  simp only [productSq, Finset.prod_pow]
  norm_num

/-- Restricting the squared-slice integral to the good event loses only a
nonnegative contribution. -/
theorem good_integral_le_J :
    (7 / 5 : ℝ) ^ 2 * (∫ x in good, productSq 9999 x) ≤ J 9999 := by
  have hpart := integral_mono_measure (μ := (volume : Measure (Fin 9999 → ℝ)).restrict good)
    (ν := (volume : Measure (Fin 9999 → ℝ))) Measure.restrict_le_self
    (Filter.Eventually.of_forall fun x => sq_nonneg (slice 9999 x))
    (integrable_slice_sq 9999)
  change (∫ x in good, slice 9999 x ^ 2) ≤ J 9999 at hpart
  have heq : (∫ x in good, slice 9999 x ^ 2) =
      (7 / 5 : ℝ) ^ 2 * (∫ x in good, productSq 9999 x) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurable_good
    intro x hx
    exact slice_sq_on_good x hx
  rwa [heq] at hpart

/-- The product-density bridge and the concentration inequality yield the
explicit lower bound for the square-profile mass on the good region. -/
theorem good_product_integral_lower :
    (17 / 20 : ℝ) * (127 / 320 : ℝ) ^ 9999 ≤
      ∫ x in good, productSq 9999 x := by
  let z : ℝ := ∫ x in good, productSq 9999 x
  have hprob : (17 / 20 : ℝ) ≤ (320 / 127 : ℝ) ^ 9999 * z := by
    have heq := product_law_real_eq 9999 good measurable_good
    change (Measure.pi (fun _ : Fin 9999 => law)).real good =
      (320 / 127 : ℝ) ^ 9999 * z at heq
    rw [← heq]
    exact profile_good_probability
  have hcancel : (127 / 320 : ℝ) ^ 9999 * (320 / 127 : ℝ) ^ 9999 = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (17 / 20 : ℝ) * (127 / 320 : ℝ) ^ 9999 ≤
        (127 / 320 : ℝ) ^ 9999 * ((320 / 127 : ℝ) ^ 9999 * z) := by
      have h := mul_le_mul_of_nonneg_left hprob
        (show 0 ≤ (127 / 320 : ℝ) ^ 9999 by positivity)
      simpa only [mul_comm (17 / 20 : ℝ)] using h
    _ = z := by rw [← mul_assoc, hcancel, one_mul]

/-- Explicit lower bound for the squared slice. -/
theorem J_lower :
    (7 / 5 : ℝ) ^ 2 * (17 / 20 : ℝ) * (127 / 320 : ℝ) ^ 9999 ≤ J 9999 := by
  have h := mul_le_mul_of_nonneg_left good_product_integral_lower
    (show 0 ≤ (7 / 5 : ℝ) ^ 2 by positivity)
  have h' : (7 / 5 : ℝ) ^ 2 * (17 / 20 : ℝ) * (127 / 320 : ℝ) ^ 9999 ≤
      (7 / 5 : ℝ) ^ 2 * (∫ x in good, productSq 9999 x) := by
    simpa only [mul_assoc] using h
  exact h'.trans good_integral_le_J

/-- The concrete 10,000-dimensional simplex test has a first-slice square
integral strictly greater than four times its total square mass. -/
theorem explicit_unscaled_margin : 4 * I 10000 < J 9999 := by
  have hbase : 4 * (127 / 320 : ℝ) < (7 / 5 : ℝ) ^ 2 * (17 / 20 : ℝ) := by
    norm_num
  have hpos : 0 < (127 / 320 : ℝ) ^ 9999 := by positivity
  have hstrict := mul_lt_mul_of_pos_right hbase hpos
  have hp : (127 / 320 : ℝ) ^ 10000 =
      (127 / 320 : ℝ) * (127 / 320 : ℝ) ^ 9999 := by
    change (127 / 320 : ℝ) ^ (9999 + 1) = _
    rw [pow_succ]
    ring
  have hi : 4 * I 10000 ≤ 4 * (127 / 320 : ℝ) * (127 / 320 : ℝ) ^ 9999 := by
    calc
      _ ≤ 4 * (127 / 320 : ℝ) ^ 10000 :=
        mul_le_mul_of_nonneg_left (I_le 10000) (by norm_num)
      _ = _ := by rw [hp]; ring
  exact hi.trans_lt (hstrict.trans_le J_lower)


/-- On the first step of the profile the value is exactly one. -/
theorem g_eq_one_on_first_block {t : ℝ} (ht : t ∈ Set.Ioc 0 (1 / 5 : ℝ)) : g t = 1 := by
  have hblock : t ∈ block (0 : Fin 7) := by
    norm_num [block, lower, upper] at ht ⊢
    exact ht
  unfold g
  rw [Finset.sum_eq_single (0 : Fin 7)]
  · simp [hblock, amplitude]
  · intro j hj hj0
    have hn : t ∉ block j := by
      intro hmem
      exact Set.disjoint_left.mp (blocks_disjoint j 0 hj0) hmem hblock
    simp [hn]
  · simp

/-- A rectangle of positive measure on which the whole simplex test is one. -/
def firstRectangle (k : ℕ) : Set (Fin k → ℝ) :=
  Set.univ.pi (fun _ : Fin k => Set.Ioc 0 (1 / 5 : ℝ))

theorem test_eq_one_on_firstRectangle (k : ℕ) {x : Fin k → ℝ}
    (hx : x ∈ firstRectangle k) : test k x = 1 := by
  classical
  have hcoord (i : Fin k) : x i ∈ Set.Ioc 0 (1 / 5 : ℝ) :=
    Set.mem_pi.mp hx i (Set.mem_univ i)
  have hsum : (∑ i, x i) ≤ (k : ℝ) * (1 / 5 : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin k, (1 / 5 : ℝ) :=
        Finset.sum_le_sum (fun i hi => (hcoord i).2)
      _ = _ := by simp
  have hbound : (∑ i, x i) ≤ (k : ℝ) := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  simp only [test, hbound, if_true]
  exact Finset.prod_eq_one (fun i hi => g_eq_one_on_first_block (hcoord i))

theorem firstRectangle_volume_pos (k : ℕ) :
    0 < (volume : Measure (Fin k → ℝ)) (firstRectangle k) := by
  unfold firstRectangle
  rw [volume_pi_pi]
  have heq : (∏ _i : Fin k, volume (Set.Ioc (0 : ℝ) (1 / 5 : ℝ))) =
      ENNReal.ofReal (1 / 5 : ℝ) ^ k := by
    simp only [Real.volume_Ioc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [heq]
  apply pos_iff_ne_zero.mpr
  exact ENNReal.pow_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))) _

/-- The denominator in the simplex variational quotient is strictly
positive, including for the explicit 10,000-dimensional test. -/
theorem I_pos (k : ℕ) : 0 < I k := by
  have hsup : firstRectangle k ⊆ Function.support (fun x : Fin k → ℝ => test k x ^ 2) := by
    intro x hx
    rw [Function.mem_support, test_eq_one_on_firstRectangle k hx]
    norm_num
  have hmeasure : 0 < (volume : Measure (Fin k → ℝ))
      (Function.support (fun x : Fin k → ℝ => test k x ^ 2)) :=
    lt_of_lt_of_le (firstRectangle_volume_pos k) (measure_mono hsup)
  exact (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) (integrable_test_sq k)).2 hmeasure

/-- Ratio form of the explicit unscaled certificate. -/
theorem explicit_unscaled_ratio : 4 < J 9999 / I 10000 := by
  exact (lt_div_iff₀ (I_pos 10000)).2 explicit_unscaled_margin


/-- A fully explicit rational lower bound for the unscaled quotient. -/
theorem explicit_unscaled_score_lower :
    (13328 / 3175 : ℝ) ≤ J 9999 / I 10000 := by
  apply (le_div_iff₀ (I_pos 10000)).2
  have hr : 0 ≤ (13328 / 3175 : ℝ) := by norm_num
  have hb : (13328 / 3175 : ℝ) * (127 / 320 : ℝ) =
      (7 / 5 : ℝ) ^ 2 * (17 / 20 : ℝ) := by norm_num
  have hp : (127 / 320 : ℝ) ^ 10000 =
      (127 / 320 : ℝ) * (127 / 320 : ℝ) ^ 9999 := by
    change (127 / 320 : ℝ) ^ (9999 + 1) = _
    rw [pow_succ, mul_comm]
  calc
    (13328 / 3175 : ℝ) * I 10000 ≤
        (13328 / 3175 : ℝ) * (127 / 320 : ℝ) ^ 10000 :=
      mul_le_mul_of_nonneg_left (I_le 10000) hr
    _ = (7 / 5 : ℝ) ^ 2 * (17 / 20 : ℝ) * (127 / 320 : ℝ) ^ 9999 := by
      rw [hp, ← mul_assoc, hb]
    _ ≤ J 9999 := J_lower

#print axioms I_le
#print axioms truncated_full
#print axioms measurable_truncated
#print axioms slice_formula
#print axioms integrable_slice_sq
#print axioms good_product_integral_lower
#print axioms explicit_unscaled_margin
#print axioms I_pos
#print axioms explicit_unscaled_ratio
#print axioms explicit_unscaled_score_lower

end Maynard.SimplexTest

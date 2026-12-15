import Submission.Maynard.ScaledLayerCertificate

/-!
# Change of variables for the independently scaled profile

For positive cutoff `T`, the profile `x ↦ test k T (T • x)` is supported
on the unit simplex.  Its mass has Jacobian `T⁻ᵏ`; the sum of the squared
coordinate slices has the same Jacobian and an additional factor `k/T`.
The last theorem transports the exact 767-dimensional layer certificate to
the unit-simplex step profile.  Smoothing is handled separately.
-/

open Set Finset MeasureTheory Filter
open scoped Topology BigOperators ENNReal

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.ScaledSimplex

open Maynard.VariationalStep Maynard.SimplexTest Maynard.SimplexScale
open Maynard.PiecewiseTest Maynard.ScaledStep Maynard.ScaledLayerCertificate

/-- The independently scaled test on the unit simplex. -/
noncomputable def F (k : ℕ) (T : ℝ) (x : Fin k → ℝ) : ℝ :=
  Maynard.ScaledStep.test k T (T • x)

noncomputable def mass (k : ℕ) (T : ℝ) : ℝ := ∫ x : Fin k → ℝ, F k T x ^ 2

noncomputable def firstSlice (m : ℕ) (T : ℝ) (x : Fin m → ℝ) : ℝ :=
  ∫ t : ℝ, F (m + 1) T (Fin.cons t x)

noncomputable def firstJ (m : ℕ) (T : ℝ) : ℝ :=
  ∫ x : Fin m → ℝ, firstSlice m T x ^ 2

noncomputable def sliceAt (m : ℕ) (T : ℝ) (i : Fin (m + 1)) (x : Fin m → ℝ) : ℝ :=
  ∫ t : ℝ, F (m + 1) T (i.insertNth t x)

noncomputable def JAt (m : ℕ) (T : ℝ) (i : Fin (m + 1)) : ℝ :=
  ∫ x : Fin m → ℝ, sliceAt m T i x ^ 2

/-- The `k`-dimensional Haar scaling identity. -/
theorem mass_eq (k : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    mass k T = (T ^ k)⁻¹ * Maynard.ScaledStep.mass k T := by
  unfold mass F Maynard.ScaledStep.mass
  have h := (volume : Measure (Fin k → ℝ)).integral_comp_smul_of_nonneg
    (fun x : Fin k → ℝ => Maynard.ScaledStep.test k T x ^ 2) T (hR := hT)
  simpa only [Module.finrank_fin_fun, smul_eq_mul] using h

/-- One-dimensional change of variables inside a slice. -/
theorem firstSlice_eq (m : ℕ) (T : ℝ) (hT : 0 < T) (x : Fin m → ℝ) :
    firstSlice m T x = T⁻¹ * Maynard.ScaledStep.slice m T (T • x) := by
  unfold firstSlice F
  simp_rw [smul_cons]
  let f : ℝ → ℝ := fun t => Maynard.ScaledStep.test (m + 1) T (Fin.cons t (T • x))
  change (∫ t : ℝ, f (T * t)) = T⁻¹ * ∫ t : ℝ, f t
  rw [Measure.integral_comp_mul_left]
  rw [abs_of_nonneg (inv_nonneg.mpr hT.le)]
  rfl

theorem firstJ_eq (m : ℕ) (T : ℝ) (hT : 0 < T) :
    firstJ m T = T⁻¹ ^ 2 * ((T ^ m)⁻¹ * Maynard.ScaledStep.sliceMass m T) := by
  unfold firstJ Maynard.ScaledStep.sliceMass
  simp_rw [firstSlice_eq m T hT, mul_pow]
  rw [integral_const_mul]
  have h := (volume : Measure (Fin m → ℝ)).integral_comp_smul_of_nonneg
    (fun x : Fin m → ℝ => Maynard.ScaledStep.slice m T x ^ 2) T (hR := hT.le)
  rw [show (∫ x : Fin m → ℝ, Maynard.ScaledStep.slice m T (T • x) ^ 2) =
      (T ^ m)⁻¹ * (∫ x : Fin m → ℝ, Maynard.ScaledStep.slice m T x ^ 2) by
    simpa only [Module.finrank_fin_fun, smul_eq_mul] using h]

/-- The test is symmetric under inserting a coordinate in any position. -/
theorem test_insertNth_eq_cons (m : ℕ) (T : ℝ) (i : Fin (m + 1)) (t : ℝ)
    (x : Fin m → ℝ) :
    Maynard.ScaledStep.test (m + 1) T (i.insertNth t x) =
      Maynard.ScaledStep.test (m + 1) T (Fin.cons t x) := by
  classical
  have hs : (∑ j : Fin (m + 1), (i.insertNth t x : Fin (m + 1) → ℝ) j) =
      (∑ j : Fin (m + 1), (Fin.cons t x : Fin (m + 1) → ℝ) j) := by
    rw [Fin.sum_insertNth, Fin.sum_univ_succ]
    simp
  have hp : (∏ j : Fin (m + 1), g ((i.insertNth t x : Fin (m + 1) → ℝ) j)) =
      (∏ j : Fin (m + 1), g ((Fin.cons t x : Fin (m + 1) → ℝ) j)) := by
    rw [Fin.prod_univ_succAbove _ i, Fin.prod_univ_succ]
    simp
  unfold Maynard.ScaledStep.test
  rw [hs, hp]

theorem F_insertNth_eq_cons (m : ℕ) (T : ℝ) (i : Fin (m + 1)) (t : ℝ)
    (x : Fin m → ℝ) : F (m + 1) T (i.insertNth t x) = F (m + 1) T (Fin.cons t x) := by
  unfold F
  rw [smul_insertNth, smul_cons]
  exact test_insertNth_eq_cons m T i _ _

theorem sliceAt_eq_first (m : ℕ) (T : ℝ) (i : Fin (m + 1)) (x : Fin m → ℝ) :
    sliceAt m T i x = firstSlice m T x := by
  unfold sliceAt firstSlice
  apply integral_congr_ae
  filter_upwards [] with t
  exact F_insertNth_eq_cons m T i t x

theorem JAt_eq_firstJ (m : ℕ) (T : ℝ) (i : Fin (m + 1)) :
    JAt m T i = firstJ m T := by
  unfold JAt firstJ
  simp_rw [sliceAt_eq_first]

theorem sum_JAt (m : ℕ) (T : ℝ) :
    (∑ i : Fin (m + 1), JAt m T i) = ((m + 1 : ℕ) : ℝ) * firstJ m T := by
  simp only [JAt_eq_firstJ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- The sum of slices has the same `T⁻ᵏ` factor as the mass, and the extra
factor `k/T`. -/
theorem sum_JAt_eq (m : ℕ) (T : ℝ) (hT : 0 < T) :
    (∑ i : Fin (m + 1), JAt m T i) =
      (((m + 1 : ℕ) : ℝ) / T) * (T ^ (m + 1))⁻¹ *
        Maynard.ScaledStep.sliceMass m T := by
  rw [sum_JAt, firstJ_eq m T hT]
  rw [show (T ^ (m + 1))⁻¹ = (T ^ m)⁻¹ * T⁻¹ by rw [pow_succ, mul_inv]]
  rw [div_eq_mul_inv]
  ring

/-- Positive cutoff makes the scaled profile supported in the unit simplex. -/
theorem support_F_subset_simplex {k : ℕ} {T : ℝ} (hT : 0 < T) :
    Function.support (F k T) ⊆ simplex k := by
  classical
  intro x hx
  have hne : F k T x ≠ 0 := Function.mem_support.mp hx
  have hcond : (∑ i : Fin k, (T • x) i) ≤ T := by
    by_contra hbad
    apply hne
    simp only [F, Maynard.ScaledStep.test, hbad, if_false]
  have hprod : (∏ i : Fin k, g ((T • x) i)) ≠ 0 := by
    have heq : F k T x = ∏ i : Fin k, g ((T • x) i) := by
      simp only [F, Maynard.ScaledStep.test, hcond, if_true]
    rwa [← heq]
  have hcoord (i : Fin k) : 0 ≤ x i := by
    have hgi : g ((T • x) i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
    have hmem : (T • x) i ∈ Set.Ioc (0 : ℝ) (127 / 5) := by
      by_contra hnot
      exact hgi (g_zero_of_not_mem _ hnot)
    have hmul : (0 : ℝ) < T * x i := by
      simpa only [Pi.smul_apply, smul_eq_mul] using hmem.1
    by_contra hnot
    have hnonpos : x i ≤ 0 := le_of_not_ge hnot
    have := mul_nonpos_of_nonneg_of_nonpos hT.le hnonpos
    linarith
  have hsum : T * (∑ i : Fin k, x i) ≤ T := by
    simpa only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum] using hcond
  have hsum1 : (∑ i : Fin k, x i) ≤ 1 := by
    apply le_of_mul_le_mul_left (a := T) ?_ hT
    simpa using hsum
  exact ⟨hcoord, hsum1⟩

theorem F_zero_of_not_mem_cube {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Fin k → ℝ} (hx : x ∉ cube k) : F k T x = 0 := by
  by_contra hne
  apply hx
  exact simplex_subset_cube k (support_F_subset_simplex hT (Function.mem_support.mpr hne))

/-- The exact unit-cube mass agrees with the full-space mass. -/
theorem unitMass_eq_mass (k : ℕ) (T : ℝ) (hT : 0 < T) :
    unitMass k (F k T) = mass k T := by
  unfold unitMass mass
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [F_zero_of_not_mem_cube hT hx]
  norm_num

theorem F_insertNth_zero_of_not_Icc (m : ℕ) (T : ℝ) (hT : 0 < T)
    (i : Fin (m + 1)) (x : Fin m → ℝ) {t : ℝ} (ht : t ∉ Set.Icc 0 1) :
    F (m + 1) T (i.insertNth t x) = 0 := by
  apply F_zero_of_not_mem_cube hT
  intro hcube
  have hcoordinate := Set.mem_univ_pi.mp hcube i
  apply ht
  simpa using hcoordinate

theorem sliceAt_eq_interval (m : ℕ) (T : ℝ) (hT : 0 < T)
    (i : Fin (m + 1)) (x : Fin m → ℝ) :
    sliceAt m T i x = ∫ t : ℝ in (0 : ℝ)..1, F (m + 1) T (i.insertNth t x) := by
  unfold sliceAt
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => F_insertNth_zero_of_not_Icc m T hT i x ht)

theorem sliceAt_zero_of_not_mem_cube (m : ℕ) (T : ℝ) (hT : 0 < T)
    (i : Fin (m + 1)) {x : Fin m → ℝ} (hx : x ∉ cube m) : sliceAt m T i x = 0 := by
  classical
  have hnot : ¬ ∀ j : Fin m, x j ∈ Set.Icc (0 : ℝ) 1 := by
    intro hall
    apply hx
    exact Set.mem_univ_pi.mpr hall
  push Not at hnot
  obtain ⟨j, hj⟩ := hnot
  have hzero (t : ℝ) : F (m + 1) T (i.insertNth t x) = 0 := by
    apply F_zero_of_not_mem_cube hT
    intro hcube
    have hcoordinate := Set.mem_univ_pi.mp hcube (i.succAbove j)
    exact hj (by simpa using hcoordinate)
  unfold sliceAt
  simp_rw [hzero, integral_zero]

/-- Exact identification with each standard unit-cube slice functional. -/
theorem unitSliceJ_eq_JAt (m : ℕ) (T : ℝ) (hT : 0 < T) (i : Fin (m + 1)) :
    unitSliceJ m (F (m + 1) T) i = JAt m T i := by
  unfold unitSliceJ JAt
  calc
    _ = ∫ x in cube m, sliceAt m T i x ^ 2 := by
      simp_rw [sliceAt_eq_interval m T hT]
    _ = ∫ x : Fin m → ℝ, sliceAt m T i x ^ 2 := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [sliceAt_zero_of_not_mem_cube m T hT i hx]
      norm_num

theorem unitMass_eq (m : ℕ) (T : ℝ) (hT : 0 < T) :
    unitMass (m + 1) (F (m + 1) T) =
      (T ^ (m + 1))⁻¹ * Maynard.ScaledStep.mass (m + 1) T := by
  rw [unitMass_eq_mass _ _ hT, mass_eq _ _ hT.le]

theorem unitSlice_sum_eq (m : ℕ) (T : ℝ) (hT : 0 < T) :
    (∑ i : Fin (m + 1), unitSliceJ m (F (m + 1) T) i) =
      (((m + 1 : ℕ) : ℝ) / T) * (T ^ (m + 1))⁻¹ *
        Maynard.ScaledStep.sliceMass m T := by
  simp_rw [unitSliceJ_eq_JAt m T hT]
  exact sum_JAt_eq m T hT

/-- The 767-dimensional step profile has strictly positive unit mass. -/
theorem step_mass_pos : 0 < unitMass 767 (F 767 848) := by
  rw [show unitMass 767 (F 767 848) = ((848 : ℝ) ^ 767)⁻¹ *
      Maynard.ScaledStep.mass 767 848 from unitMass_eq 766 848 (by norm_num)]
  exact mul_pos (by positivity) (Maynard.ScaledStep.mass_pos 767 848 (by norm_num))

/-- Certified score of the step profile before smoothing. -/
theorem step_score_lower :
    (3365980267 / 841375000 : ℝ) ≤
      (∑ i : Fin 767, unitSliceJ 766 (F 767 848) i) / unitMass 767 (F 767 848) := by
  apply (le_div_iff₀ step_mass_pos).2
  let B : ℝ := (127 / 320 : ℝ) ^ 766
  have hp : (127 / 320 : ℝ) ^ 767 = (127 / 320 : ℝ) * B := by
    dsimp [B]
    change (127 / 320 : ℝ) ^ (766 + 1) = _
    rw [pow_succ, mul_comm]
  have hr : 0 ≤ (3365980267 / 841375000 : ℝ) := by norm_num
  have hf : 0 ≤ (767 / 848 : ℝ) := by norm_num
  have hnum : (3365980267 / 841375000 : ℝ) * (127 / 320) =
      (767 / 848) * (4388501 / 2500000) := by norm_num
  have hraw : (3365980267 / 841375000 : ℝ) * Maynard.ScaledStep.mass 767 848 ≤
      (767 / 848 : ℝ) * Maynard.ScaledStep.sliceMass 766 848 := by
    calc
      _ ≤ (3365980267 / 841375000 : ℝ) * (127 / 320 : ℝ) ^ 767 :=
        mul_le_mul_of_nonneg_left (Maynard.ScaledStep.mass_le 767 848) hr
      _ = (767 / 848 : ℝ) * ((4388501 / 2500000 : ℝ) * B) := by
        rw [hp, ← mul_assoc, hnum, mul_assoc]
      _ ≤ (767 / 848 : ℝ) * Maynard.ScaledStep.sliceMass 766 848 :=
        mul_le_mul_of_nonneg_left sliceMass_lower hf
  have hc : 0 ≤ ((848 : ℝ) ^ 767)⁻¹ := by positivity
  rw [show unitMass 767 (F 767 848) = ((848 : ℝ) ^ 767)⁻¹ *
      Maynard.ScaledStep.mass 767 848 from unitMass_eq 766 848 (by norm_num)]
  rw [show (∑ i : Fin 767, unitSliceJ 766 (F 767 848) i) =
      (767 / 848 : ℝ) * ((848 : ℝ) ^ 767)⁻¹ *
        Maynard.ScaledStep.sliceMass 766 848 from unitSlice_sum_eq 766 848 (by norm_num)]
  calc
    (3365980267 / 841375000 : ℝ) *
        (((848 : ℝ) ^ 767)⁻¹ * Maynard.ScaledStep.mass 767 848) =
        ((848 : ℝ) ^ 767)⁻¹ *
          ((3365980267 / 841375000 : ℝ) * Maynard.ScaledStep.mass 767 848) := by
      exact mul_left_comm _ _ _
    _ ≤ ((848 : ℝ) ^ 767)⁻¹ *
        ((767 / 848 : ℝ) * Maynard.ScaledStep.sliceMass 766 848) :=
      mul_le_mul_of_nonneg_left hraw hc
    _ = (767 / 848 : ℝ) * ((848 : ℝ) ^ 767)⁻¹ *
        Maynard.ScaledStep.sliceMass 766 848 := by
      exact (mul_left_comm ((848 : ℝ) ^ 767)⁻¹ (767 / 848 : ℝ) _).trans
        (mul_assoc (767 / 848 : ℝ) ((848 : ℝ) ^ 767)⁻¹ _).symm

private theorem rearrange_four (c a b z : ℝ) : c * ((a * b) * z) = a * (b * c * z) := by
  ring

/-- The 767-dimensional independently scaled step profile satisfies the
strict detector inequality on the standard unit simplex. -/
theorem step_detector_margin :
    unitMass 767 (F 767 848) < ((1 / 4 : ℝ) - 1 / 50000) *
      ∑ i : Fin 767, unitSliceJ 766 (F 767 848) i := by
  let B : ℝ := (127 / 320 : ℝ) ^ 766
  have hB : 0 < B := by dsimp [B]; positivity
  have hp : (127 / 320 : ℝ) ^ 767 = (127 / 320 : ℝ) * B := by
    dsimp [B]
    change (127 / 320 : ℝ) ^ (766 + 1) = _
    rw [pow_succ, mul_comm]
  have hfac : 0 ≤ ((1 / 4 : ℝ) - 1 / 50000) * (767 / 848) := by norm_num
  have hraw : Maynard.ScaledStep.mass 767 848 <
      (((1 / 4 : ℝ) - 1 / 50000) * (767 / 848)) *
        Maynard.ScaledStep.sliceMass 766 848 := by
    calc
      Maynard.ScaledStep.mass 767 848 ≤ (127 / 320 : ℝ) ^ 767 :=
        Maynard.ScaledStep.mass_le 767 848
      _ = (127 / 320 : ℝ) * B := hp
      _ < (((1 / 4 : ℝ) - 1 / 50000) * (767 / 848) *
          (4388501 / 2500000)) * B :=
        mul_lt_mul_of_pos_right numerical_margin hB
      _ = (((1 / 4 : ℝ) - 1 / 50000) * (767 / 848)) *
          ((4388501 / 2500000) * B) := by rw [mul_assoc]
      _ ≤ (((1 / 4 : ℝ) - 1 / 50000) * (767 / 848)) *
          Maynard.ScaledStep.sliceMass 766 848 :=
        mul_le_mul_of_nonneg_left sliceMass_lower hfac
  have hc : 0 < ((848 : ℝ) ^ 767)⁻¹ := by positivity
  rw [show unitMass 767 (F 767 848) = ((848 : ℝ) ^ 767)⁻¹ *
      Maynard.ScaledStep.mass 767 848 from unitMass_eq 766 848 (by norm_num)]
  rw [show (∑ i : Fin 767, unitSliceJ 766 (F 767 848) i) =
      (767 / 848 : ℝ) * ((848 : ℝ) ^ 767)⁻¹ *
        Maynard.ScaledStep.sliceMass 766 848 from unitSlice_sum_eq 766 848 (by norm_num)]
  calc
    ((848 : ℝ) ^ 767)⁻¹ * Maynard.ScaledStep.mass 767 848 <
        ((848 : ℝ) ^ 767)⁻¹ *
          ((((1 / 4 : ℝ) - 1 / 50000) * (767 / 848)) *
            Maynard.ScaledStep.sliceMass 766 848) := mul_lt_mul_of_pos_left hraw hc
    _ = ((1 / 4 : ℝ) - 1 / 50000) *
        ((767 / 848 : ℝ) * ((848 : ℝ) ^ 767)⁻¹ *
          Maynard.ScaledStep.sliceMass 766 848) := by
      exact rearrange_four _ _ _ _

#print axioms mass_eq
#print axioms sum_JAt_eq
#print axioms support_F_subset_simplex
#print axioms unitMass_eq
#print axioms unitSlice_sum_eq
#print axioms step_mass_pos
#print axioms step_score_lower
#print axioms step_detector_margin

end Maynard.ScaledSimplex

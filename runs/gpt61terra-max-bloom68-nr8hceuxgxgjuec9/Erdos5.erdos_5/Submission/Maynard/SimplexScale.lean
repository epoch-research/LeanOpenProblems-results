import Submission.Maynard.SimplexTest

/-!
# Scaling the explicit test to Maynard's unit simplex

This module transports the verified unscaled `10,000`-variable integral
inequality to the standard unit-simplex normalization.  The change of
variables is the finite-dimensional Haar scaling theorem, and all coordinate
slices are shown equal by symmetry.

The resulting integral certificate is not a prime-gap theorem.  Applying a
Maynard sieve still requires evaluating its arithmetic local main terms for
suitable coefficients, and the precise regularity class needed there must
be connected to this step profile.
-/

open Set Finset MeasureTheory Filter
open scoped Topology BigOperators ENNReal

namespace Maynard.SimplexScale

open Maynard.VariationalStep Maynard.SimplexTest

/-- Scale factor for `m+1` coordinates. -/
noncomputable def K (m : ℕ) : ℝ := ((m + 1 : ℕ) : ℝ)

theorem K_pos (m : ℕ) : 0 < K m := by
  unfold K
  exact_mod_cast (Nat.zero_lt_succ m)

/-- The product test scaled to the unit simplex. -/
noncomputable def F (k : ℕ) (x : Fin k → ℝ) : ℝ := test k ((k : ℝ) • x)

noncomputable def mass (k : ℕ) : ℝ := ∫ x : Fin k → ℝ, F k x ^ 2

noncomputable def firstSlice (m : ℕ) (x : Fin m → ℝ) : ℝ :=
  ∫ t : ℝ, F (m + 1) (Fin.cons t x)

noncomputable def firstJ (m : ℕ) : ℝ := ∫ x : Fin m → ℝ, firstSlice m x ^ 2

/-- Exact `k`-dimensional change of variables. -/
theorem mass_eq (k : ℕ) : mass k = (((k : ℝ) ^ k)⁻¹) * I k := by
  unfold mass F I
  have h := (volume : Measure (Fin k → ℝ)).integral_comp_smul_of_nonneg
    (fun x : Fin k → ℝ => test k x ^ 2) (k : ℝ) (hR := Nat.cast_nonneg k)
  simpa only [Module.finrank_fin_fun, smul_eq_mul] using h

/-- Simultaneous scalar multiplication commutes with `Fin.cons`. -/
theorem smul_cons (m : ℕ) (r t : ℝ) (x : Fin m → ℝ) :
    r • (Fin.cons t x : Fin (m + 1) → ℝ) = Fin.cons (r * t) (r • x) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [Pi.smul_apply, smul_eq_mul]
  | succ j => simp [Pi.smul_apply, smul_eq_mul]

/-- One-dimensional change of variables inside a slice. -/
theorem firstSlice_eq (m : ℕ) (x : Fin m → ℝ) :
    firstSlice m x = (K m)⁻¹ * slice m (K m • x) := by
  unfold firstSlice F
  change (∫ t : ℝ, test (m + 1) (K m • (Fin.cons t x : Fin (m + 1) → ℝ))) = _
  simp_rw [smul_cons]
  let f : ℝ → ℝ := fun t => test (m + 1) (Fin.cons t (K m • x))
  change (∫ t : ℝ, f (K m * t)) = (K m)⁻¹ * ∫ t : ℝ, f t
  rw [Measure.integral_comp_mul_left]
  rw [abs_of_nonneg (inv_nonneg.mpr (K_pos m).le)]
  rfl

/-- Exact change of variables for the squared first-slice integral. -/
theorem firstJ_eq (m : ℕ) :
    firstJ m = (K m)⁻¹ ^ 2 * ((K m ^ m)⁻¹ * J m) := by
  unfold firstJ J
  simp_rw [firstSlice_eq, mul_pow]
  rw [integral_const_mul]
  have h := (volume : Measure (Fin m → ℝ)).integral_comp_smul_of_nonneg
    (fun x : Fin m → ℝ => slice m x ^ 2) (K m) (hR := (K_pos m).le)
  rw [show (∫ x : Fin m → ℝ, slice m (K m • x) ^ 2) =
      (K m ^ m)⁻¹ * (∫ x : Fin m → ℝ, slice m x ^ 2) by
    simpa only [Module.finrank_fin_fun, smul_eq_mul] using h]


/-- Scalar multiplication commutes with insertion at an arbitrary
coordinate. -/
theorem smul_insertNth (m : ℕ) (i : Fin (m + 1)) (r t : ℝ)
    (x : Fin m → ℝ) :
    r • (i.insertNth t x : Fin (m + 1) → ℝ) =
      i.insertNth (r * t) (r • x) := by
  funext j
  induction j using i.succAboveCases with
  | x => simp [Pi.smul_apply, smul_eq_mul]
  | p j => simp [Pi.smul_apply, smul_eq_mul]

/-- Inserting a coordinate anywhere produces the same unscaled test value;
the product and the simplex constraint are both symmetric. -/
theorem test_insertNth_eq_cons (m : ℕ) (i : Fin (m + 1)) (t : ℝ)
    (x : Fin m → ℝ) :
    test (m + 1) (i.insertNth t x) = test (m + 1) (Fin.cons t x) := by
  classical
  have hs : (∑ j : Fin (m + 1), (i.insertNth t x : Fin (m + 1) → ℝ) j) =
      (∑ j : Fin (m + 1), (Fin.cons t x : Fin (m + 1) → ℝ) j) := by
    rw [Fin.sum_insertNth, Fin.sum_univ_succ]
    simp
  have hp : (∏ j : Fin (m + 1), g ((i.insertNth t x : Fin (m + 1) → ℝ) j)) =
      (∏ j : Fin (m + 1), g ((Fin.cons t x : Fin (m + 1) → ℝ) j)) := by
    rw [Fin.prod_univ_succAbove _ i, Fin.prod_univ_succ]
    simp
  unfold test
  rw [hs, hp]

/-- The same symmetry holds after scaling to the unit simplex. -/
theorem F_insertNth_eq_cons (m : ℕ) (i : Fin (m + 1)) (t : ℝ)
    (x : Fin m → ℝ) :
    F (m + 1) (i.insertNth t x) = F (m + 1) (Fin.cons t x) := by
  unfold F
  rw [smul_insertNth, smul_cons]
  exact test_insertNth_eq_cons m i _ _

/-- Inner integral in any chosen coordinate of the unit-simplex test. -/
noncomputable def sliceAt (m : ℕ) (i : Fin (m + 1)) (x : Fin m → ℝ) : ℝ :=
  ∫ t : ℝ, F (m + 1) (i.insertNth t x)

/-- Maynard's squared slice integral for a chosen coordinate. -/
noncomputable def JAt (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  ∫ x : Fin m → ℝ, sliceAt m i x ^ 2

theorem sliceAt_eq_first (m : ℕ) (i : Fin (m + 1)) (x : Fin m → ℝ) :
    sliceAt m i x = firstSlice m x := by
  unfold sliceAt firstSlice
  apply integral_congr_ae
  filter_upwards [] with t
  exact F_insertNth_eq_cons m i t x

theorem JAt_eq_firstJ (m : ℕ) (i : Fin (m + 1)) : JAt m i = firstJ m := by
  unfold JAt firstJ
  simp_rw [sliceAt_eq_first]

theorem sum_JAt (m : ℕ) :
    (∑ i : Fin (m + 1), JAt m i) = K m * firstJ m := by
  simp only [JAt_eq_firstJ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, K]

/-- The Jacobian in the outer slice and the Jacobian in the inner integral
combine so that summing all `m+1` coordinates gives the same `k`-dimensional
factor as the mass. -/
theorem K_mul_firstJ_eq (m : ℕ) :
    K m * firstJ m = (K m ^ (m + 1))⁻¹ * J m := by
  rw [firstJ_eq, show K m ^ (m + 1) = K m ^ m * K m from pow_succ _ _, mul_inv]
  have hk : K m ≠ 0 := ne_of_gt (K_pos m)
  calc
    _ = (K m * (K m)⁻¹) * ((K m ^ m)⁻¹ * (K m)⁻¹ * J m) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hk, one_mul]

/-- A strict unscaled slice margin becomes the standard unit-simplex margin
between the sum of all coordinate slices and four times the mass. -/
theorem scaled_margin_of_unscaled (m : ℕ) (h : 4 * I (m + 1) < J m) :
    4 * mass (m + 1) < ∑ i : Fin (m + 1), JAt m i := by
  have hmass : mass (m + 1) = (K m ^ (m + 1))⁻¹ * I (m + 1) := by
    simpa only [K] using mass_eq (m + 1)
  have hfactor : 0 < (K m ^ (m + 1))⁻¹ := inv_pos.mpr (pow_pos (K_pos m) _)
  calc
    4 * mass (m + 1) = (K m ^ (m + 1))⁻¹ * (4 * I (m + 1)) := by rw [hmass]; ring
    _ < (K m ^ (m + 1))⁻¹ * J m := mul_lt_mul_of_pos_left h hfactor
    _ = K m * firstJ m := (K_mul_firstJ_eq m).symm
    _ = ∑ i : Fin (m + 1), JAt m i := (sum_JAt m).symm

/-- Explicit integral certificate on the unit simplex. -/
theorem explicit_scaled_margin :
    4 * mass 10000 < ∑ i : Fin 10000, JAt 9999 i := by
  exact scaled_margin_of_unscaled 9999 explicit_unscaled_margin

theorem mass_pos {k : ℕ} (hk : 0 < k) : 0 < mass k := by
  rw [mass_eq]
  exact mul_pos (inv_pos.mpr (pow_pos (by exact_mod_cast hk) _)) (I_pos k)

/-- The actual unit-simplex integral quotient of this explicit test exceeds
four.  This is an analytic certificate, not yet an arithmetic sieve
theorem. -/
theorem explicit_scaled_ratio :
    (4 : ℝ) < (∑ i : Fin 10000, JAt 9999 i) / mass 10000 := by
  exact (lt_div_iff₀ (mass_pos (by norm_num))).2 explicit_scaled_margin



/-- The unit-simplex quotient is exactly the unscaled first-slice quotient. -/
theorem scaled_quotient_eq (m : ℕ) :
    (∑ i : Fin (m + 1), JAt m i) / mass (m + 1) = J m / I (m + 1) := by
  rw [sum_JAt, K_mul_firstJ_eq]
  have hmass : mass (m + 1) = (K m ^ (m + 1))⁻¹ * I (m + 1) := by
    simpa only [K] using mass_eq (m + 1)
  rw [hmass]
  exact mul_div_mul_left _ _ (ne_of_gt (inv_pos.mpr (pow_pos (K_pos m) _)))

/-- A rational lower bound, strictly greater than four, for the actual
unit-simplex integral quotient of the explicit test. -/
theorem explicit_scaled_score_lower :
    (13328 / 3175 : ℝ) ≤ (∑ i : Fin 10000, JAt 9999 i) / mass 10000 := by
  rw [scaled_quotient_eq 9999]
  exact explicit_unscaled_score_lower

/-- The standard closed unit simplex and unit cube. -/
def simplex (k : ℕ) : Set (Fin k → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1}

def cube (k : ℕ) : Set (Fin k → ℝ) :=
  Set.univ.pi (fun _ : Fin k => Set.Icc (0 : ℝ) 1)

theorem simplex_subset_cube (k : ℕ) : simplex k ⊆ cube k := by
  intro x hx
  apply Set.mem_univ_pi.mpr
  intro i
  have hsum : x i ≤ ∑ j, x j :=
    Finset.single_le_sum (fun j hj => hx.1 j) (Finset.mem_univ i)
  exact ⟨hx.1 i, hsum.trans hx.2⟩

/-- The scaled profile is supported in the unit simplex. -/
theorem support_F_subset_simplex {k : ℕ} (hk : 0 < k) :
    Function.support (F k) ⊆ simplex k := by
  classical
  intro x hx
  have hne : F k x ≠ 0 := Function.mem_support.mp hx
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hcond : (∑ i : Fin k, ((k : ℝ) • x) i) ≤ (k : ℝ) := by
    by_contra hbad
    apply hne
    simp only [F, test, hbad, if_false]
  have hprod : (∏ i : Fin k, g (((k : ℝ) • x) i)) ≠ 0 := by
    have heq : F k x = ∏ i : Fin k, g (((k : ℝ) • x) i) := by
      simp only [F, test, hcond, if_true]
    rwa [← heq]
  have hcoord (i : Fin k) : 0 ≤ x i := by
    have hgi : g (((k : ℝ) • x) i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
    have hmem : ((k : ℝ) • x) i ∈ Set.Ioc (0 : ℝ) (127 / 5) := by
      by_contra hnot
      exact hgi (g_zero_of_not_mem _ hnot)
    have hmul : (0 : ℝ) < (k : ℝ) * x i := by
      simpa only [Pi.smul_apply, smul_eq_mul] using hmem.1
    by_contra hnot
    have hnonpos : x i ≤ 0 := le_of_not_ge hnot
    have := mul_nonpos_of_nonneg_of_nonpos hkr.le hnonpos
    linarith
  have hsum : (k : ℝ) * (∑ i : Fin k, x i) ≤ (k : ℝ) := by
    simpa only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum] using hcond
  have hsum1 : (∑ i : Fin k, x i) ≤ 1 := by
    apply le_of_mul_le_mul_left (a := (k : ℝ)) ?_ hkr
    simpa using hsum
  exact ⟨hcoord, hsum1⟩

theorem F_zero_of_not_mem_cube {k : ℕ} (hk : 0 < k)
    {x : Fin k → ℝ} (hx : x ∉ cube k) : F k x = 0 := by
  by_contra hne
  apply hx
  exact simplex_subset_cube k (support_F_subset_simplex hk (Function.mem_support.mpr hne))

/-- The full-space mass equals the usual cube-restricted simplex integral. -/
theorem mass_eq_integral_cube {k : ℕ} (hk : 0 < k) :
    mass k = ∫ x in cube k, F k x ^ 2 := by
  unfold mass
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [F_zero_of_not_mem_cube hk hx]
  norm_num

/-- In a coordinate slice the integrand vanishes outside `[0,1]`. -/
theorem F_insertNth_zero_of_not_Icc (m : ℕ) (i : Fin (m + 1))
    (x : Fin m → ℝ) {t : ℝ} (ht : t ∉ Set.Icc 0 1) :
    F (m + 1) (i.insertNth t x) = 0 := by
  apply F_zero_of_not_mem_cube (by omega)
  intro hcube
  have hcoordinate := Set.mem_univ_pi.mp hcube i
  apply ht
  simpa using hcoordinate

/-- The full-line inner slice is exactly the standard integral from zero to
one. -/
theorem sliceAt_eq_interval (m : ℕ) (i : Fin (m + 1)) (x : Fin m → ℝ) :
    sliceAt m i x = ∫ t : ℝ in (0 : ℝ)..1, F (m + 1) (i.insertNth t x) := by
  unfold sliceAt
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => F_insertNth_zero_of_not_Icc m i x ht)

/-- The outer slice is also supported on the lower-dimensional cube. -/
theorem sliceAt_zero_of_not_mem_cube (m : ℕ) (i : Fin (m + 1))
    {x : Fin m → ℝ} (hx : x ∉ cube m) : sliceAt m i x = 0 := by
  classical
  have hnot : ¬ ∀ j : Fin m, x j ∈ Set.Icc (0 : ℝ) 1 := by
    intro hall
    apply hx
    exact Set.mem_univ_pi.mpr hall
  push Not at hnot
  obtain ⟨j, hj⟩ := hnot
  have hzero (t : ℝ) : F (m + 1) (i.insertNth t x) = 0 := by
    apply F_zero_of_not_mem_cube (by omega)
    intro hcube
    have hcoordinate := Set.mem_univ_pi.mp hcube (i.succAbove j)
    exact hj (by simpa using hcoordinate)
  unfold sliceAt
  simp_rw [hzero, integral_zero]

/-- The squared slice is exactly the cube integral of the standard
zero-to-one coordinate integral. -/
theorem JAt_eq_integral_cube (m : ℕ) (i : Fin (m + 1)) :
    JAt m i = ∫ x in cube m,
      (∫ t : ℝ in (0 : ℝ)..1, F (m + 1) (i.insertNth t x)) ^ 2 := by
  calc
    JAt m i = ∫ x in cube m, sliceAt m i x ^ 2 := by
      unfold JAt
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [sliceAt_zero_of_not_mem_cube m i hx]
      norm_num
    _ = _ := by simp_rw [sliceAt_eq_interval]

#print axioms mass_eq
#print axioms firstSlice_eq
#print axioms firstJ_eq
#print axioms F_insertNth_eq_cons
#print axioms explicit_scaled_margin
#print axioms explicit_scaled_ratio
#print axioms explicit_scaled_score_lower
#print axioms support_F_subset_simplex
#print axioms mass_eq_integral_cube
#print axioms JAt_eq_integral_cube

end Maynard.SimplexScale

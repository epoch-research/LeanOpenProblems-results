import Submission.Maynard.SimplexScale

/-!
# Regularity of the explicit simplex test

The high-dimensional witness is a finite step function.  This file makes its
regularity precise: outside finitely many coordinate and simplex-boundary
hyperplanes it is locally constant, hence infinitely differentiable with
zero derivative.  The exceptional hyperplanes have Lebesgue measure zero.
We also prove a pointwise bound by one and support in the unit simplex.

This does not by itself establish Maynard's arithmetic main-term theorem;
when applying a sieve theorem its exact regularity hypotheses must still be
matched, including any treatment of jump faces.
-/

open Filter Set Finset MeasureTheory
open scoped Topology BigOperators ENNReal

namespace Maynard.PiecewiseTest

open Maynard.VariationalStep Maynard.SimplexTest Maynard.SimplexScale

/-- A single step indicator is locally constant away from its two ends. -/
theorem block_eventually_constant (j : Fin 7) {t : ℝ}
    (hlow : t ≠ lower j) (hupp : t ≠ upper j) :
    ∀ᶠ u : ℝ in 𝓝 t,
      (block j).indicator (fun _ => amplitude j) u =
        (block j).indicator (fun _ => amplitude j) t := by
  by_cases hleft : t < lower j
  · have ht : t ∉ block j := by
      simp only [block, Set.mem_Ioc, not_and]
      intro h
      linarith
    filter_upwards [eventually_lt_nhds hleft] with u hu
    have hu' : u ∉ block j := by
      simp only [block, Set.mem_Ioc, not_and]
      intro h
      linarith
    simp [ht, hu']
  · have hleft' : lower j < t :=
      lt_of_le_of_ne (le_of_not_gt hleft) (Ne.symm hlow)
    by_cases hright : t < upper j
    · have ht : t ∈ block j := ⟨hleft', hright.le⟩
      filter_upwards [eventually_gt_nhds hleft', eventually_lt_nhds hright] with u hu₁ hu₂
      have hu : u ∈ block j := ⟨hu₁, hu₂.le⟩
      simp [ht, hu]
    · have hright' : upper j < t :=
        lt_of_le_of_ne (le_of_not_gt hright) (Ne.symm hupp)
      have ht : t ∉ block j := by
        simp only [block, Set.mem_Ioc, not_and]
        intro h
        linarith
      filter_upwards [eventually_gt_nhds hright'] with u hu
      have hu' : u ∉ block j := by
        simp only [block, Set.mem_Ioc, not_and]
        intro h
        linarith
      simp [ht, hu']

/-- The seven-step profile is locally constant away from its finitely many
endpoints. -/
theorem g_eventually_constant {t : ℝ}
    (hlow : ∀ j : Fin 7, t ≠ lower j)
    (hupp : ∀ j : Fin 7, t ≠ upper j) :
    g =ᶠ[𝓝 t] fun _ => g t := by
  have hall : ∀ᶠ u : ℝ in 𝓝 t, ∀ j : Fin 7,
      (block j).indicator (fun _ => amplitude j) u =
        (block j).indicator (fun _ => amplitude j) t :=
    Filter.eventually_all.mpr (fun j => block_eventually_constant j (hlow j) (hupp j))
  filter_upwards [hall] with u hu
  unfold g
  exact Finset.sum_congr rfl (fun j hj => hu j)

/-- A regular point avoids the simplex boundary and all coordinate step
boundaries.  The exceptional set is explicitly a finite union of affine
hyperplanes. -/
def Regular (k : ℕ) (x : Fin k → ℝ) : Prop :=
  (∑ i, x i) ≠ 1 ∧
    ∀ i : Fin k, ∀ j : Fin 7,
      (k : ℝ) * x i ≠ lower j ∧ (k : ℝ) * x i ≠ upper j

/-- Away from those finite hyperplanes, the entire scaled test is locally
constant. -/
theorem F_eventually_constant {k : ℕ} (hk : 0 < k) {x : Fin k → ℝ}
    (hx : Regular k x) : F k =ᶠ[𝓝 x] fun _ => F k x := by
  classical
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hcut : (∑ i : Fin k, ((k : ℝ) • x) i) ≠ (k : ℝ) := by
    intro heq
    apply hx.1
    apply mul_left_cancel₀ (ne_of_gt hkr)
    simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_one] using heq
  have hsumcont : Continuous (fun y : Fin k → ℝ => ∑ i, ((k : ℝ) • y) i) := by
    apply continuous_finsetSum
    intro i hi
    fun_prop
  have hstable : ∀ᶠ y : Fin k → ℝ in 𝓝 x,
      ((∑ i, ((k : ℝ) • y) i) ≤ (k : ℝ) ↔
        (∑ i, ((k : ℝ) • x) i) ≤ (k : ℝ)) := by
    rcases lt_or_gt_of_ne hcut with hlt | hgt
    · filter_upwards [hsumcont.continuousAt.eventually (eventually_lt_nhds hlt)] with y hy
      simp only [le_of_lt hy, le_of_lt hlt, iff_true]
    · filter_upwards [hsumcont.continuousAt.eventually (eventually_gt_nhds hgt)] with y hy
      simp only [not_le_of_gt hy, not_le_of_gt hgt, iff_false, not_false_eq_true]
  have hsteps : ∀ᶠ y : Fin k → ℝ in 𝓝 x, ∀ i : Fin k,
      g (((k : ℝ) • y) i) = g (((k : ℝ) • x) i) := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : Continuous (fun y : Fin k → ℝ => ((k : ℝ) • y) i) := by fun_prop
    have hg : ∀ᶠ z : ℝ in 𝓝 (((k : ℝ) • x) i),
        g z = g (((k : ℝ) • x) i) := by
      apply g_eventually_constant
      · intro j
        simpa only [Pi.smul_apply, smul_eq_mul] using (hx.2 i j).1
      · intro j
        simpa only [Pi.smul_apply, smul_eq_mul] using (hx.2 i j).2
    exact hc.continuousAt.eventually hg
  filter_upwards [hstable, hsteps] with y hy hs
  by_cases hc : (∑ i : Fin k, ((k : ℝ) • x) i) ≤ (k : ℝ)
  · have hyc := hy.mpr hc
    simp only [F, test, hc, hyc, if_true]
    exact Finset.prod_congr rfl (fun i hi => hs i)
  · have hyc : ¬ (∑ i : Fin k, ((k : ℝ) • y) i) ≤ (k : ℝ) := fun h => hc (hy.mp h)
    simp only [F, test, hc, hyc, if_false]

/-- In particular, all derivatives exist and the first derivative is zero
at every regular point. -/
theorem F_contDiffAt_of_regular {k : ℕ} (hk : 0 < k) {x : Fin k → ℝ}
    (hx : Regular k x) (n : ℕ) : ContDiffAt ℝ n (F k) x :=
  contDiffAt_const.congr_of_eventuallyEq (F_eventually_constant hk hx)

theorem F_hasFDerivAt_zero_of_regular {k : ℕ} (hk : 0 < k) {x : Fin k → ℝ}
    (hx : Regular k x) : HasFDerivAt (F k) (0 : (Fin k → ℝ) →L[ℝ] ℝ) x :=
  (hasFDerivAt_const (F k x) x).congr_of_eventuallyEq (F_eventually_constant hk hx)

/-- Linear coordinate-sum map. -/
noncomputable def sumLinear (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

/-- The hyperplane `∑ xᵢ = 1` is null in every finite dimension. -/
theorem sum_plane_null (k : ℕ) :
    (volume : Measure (Fin k → ℝ)) {x | (∑ i, x i) = (1 : ℝ)} = 0 := by
  let A : AffineSubspace ℝ (Fin k → ℝ) :=
    AffineSubspace.comap (sumLinear k).toAffineMap (affineSpan ℝ ({1} : Set ℝ))
  have hA : (A : Set (Fin k → ℝ)) = {x | (∑ i, x i) = (1 : ℝ)} := by
    ext x
    simp [A, sumLinear, AffineSubspace.mem_comap,
      AffineSubspace.mem_affineSpan_singleton]
  have hne : A ≠ ⊤ := by
    intro heq
    have hz : (0 : Fin k → ℝ) ∈ A := by rw [heq]; simp
    change (0 : Fin k → ℝ) ∈ (A : Set (Fin k → ℝ)) at hz
    rw [hA] at hz
    simp at hz
  have h := Measure.addHaar_affineSubspace (volume : Measure (Fin k → ℝ)) A hne
  rwa [hA] at h

/-- Each coordinate hyperplane is null. -/
theorem coordinate_plane_null (k : ℕ) (i : Fin k) (a : ℝ) :
    (volume : Measure (Fin k → ℝ)) {x | x i = a} = 0 := by
  rw [MeasureTheory.volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin k => (volume : Measure ℝ)) i a

/-- The regularity hypotheses hold almost everywhere for every positive
finite dimension. -/
theorem ae_regular {k : ℕ} (hk : 0 < k) :
    ∀ᵐ x : Fin k → ℝ, Regular k x := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : ∀ᵐ x : Fin k → ℝ, (∑ i, x i) ≠ 1 := by
    apply ae_iff.mpr
    simpa only [not_not] using sum_plane_null k
  have hcoord (i : Fin k) (a : ℝ) :
      ∀ᵐ x : Fin k → ℝ, (k : ℝ) * x i ≠ a := by
    have hbase : ∀ᵐ x : Fin k → ℝ, x i ≠ a / (k : ℝ) := by
      apply ae_iff.mpr
      simpa only [not_not] using coordinate_plane_null k i (a / (k : ℝ))
    filter_upwards [hbase] with x hx heq
    apply hx
    apply (eq_div_iff (ne_of_gt hkr)).2
    simpa only [mul_comm] using heq
  have hcoords : ∀ᵐ x : Fin k → ℝ, ∀ i : Fin k, ∀ j : Fin 7,
      (k : ℝ) * x i ≠ lower j ∧ (k : ℝ) * x i ≠ upper j := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    exact (hcoord i (lower j)).and (hcoord i (upper j))
  filter_upwards [hsum, hcoords] with x h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The explicit unit-simplex test is infinitely differentiable almost
everywhere, with zero derivative off its jump faces. -/
theorem ae_F_hasFDerivAt_zero {k : ℕ} (hk : 0 < k) :
    ∀ᵐ x : Fin k → ℝ, HasFDerivAt (F k) (0 : (Fin k → ℝ) →L[ℝ] ℝ) x := by
  filter_upwards [ae_regular hk] with x hx
  exact F_hasFDerivAt_zero_of_regular hk hx



/-- A function is finitely piecewise constant if a finite family of proper
linear hyperplanes contains all its potential discontinuities, and it is
locally constant at every point outside them. -/
def FinitelyPiecewiseConstant {k : ℕ} (f : (Fin k → ℝ) → ℝ) : Prop :=
  ∃ (n : ℕ) (L : Fin n → (Fin k → ℝ) →ₗ[ℝ] ℝ) (a : Fin n → ℝ),
    (∀ j, L j ≠ 0) ∧
    ∀ x, (∀ j, L j x ≠ a j) → f =ᶠ[𝓝 x] fun _ => f x

/-- One simplex face and two endpoints for every step/coordinate pair. -/
abbrev BoundaryIndex (k : ℕ) := Unit ⊕ (Fin k × Fin 7 × Bool)

noncomputable def boundaryForm (k : ℕ) : BoundaryIndex k → (Fin k → ℝ) →ₗ[ℝ] ℝ
  | .inl _ => sumLinear k
  | .inr (i, _, _) => (k : ℝ) • LinearMap.proj i

noncomputable def boundaryValue (k : ℕ) : BoundaryIndex k → ℝ
  | .inl _ => 1
  | .inr (_, j, b) => if b then upper j else lower j

theorem regular_of_avoids_boundaries (k : ℕ) (x : Fin k → ℝ)
    (h : ∀ b : BoundaryIndex k, boundaryForm k b x ≠ boundaryValue k b) : Regular k x := by
  constructor
  · simpa [boundaryForm, boundaryValue, sumLinear] using h (.inl ())
  · intro i j
    constructor
    · simpa [boundaryForm, boundaryValue] using h (.inr (i, j, false))
    · simpa [boundaryForm, boundaryValue] using h (.inr (i, j, true))

theorem boundaryForm_ne_zero {k : ℕ} (hk : 0 < k) (b : BoundaryIndex k) :
    boundaryForm k b ≠ 0 := by
  classical
  rcases b with u | ⟨i, j, flag⟩
  · intro heq
    let i : Fin k := ⟨0, hk⟩
    have hz := congrArg (fun L : (Fin k → ℝ) →ₗ[ℝ] ℝ => L (Pi.single i (1 : ℝ))) heq
    simp [boundaryForm, sumLinear] at hz
  · intro heq
    have hz := congrArg (fun L : (Fin k → ℝ) →ₗ[ℝ] ℝ => L (Pi.single i (1 : ℝ))) heq
    have hkzero : (k : ℝ) = 0 := by simpa [boundaryForm] using hz
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    exact (ne_of_gt hkpos) hkzero

/-- The explicit witness really has a finite proper-hyperplane partition,
not merely almost-everywhere differentiability. -/
theorem F_finitely_piecewise_constant {k : ℕ} (hk : 0 < k) :
    FinitelyPiecewiseConstant (F k) := by
  classical
  let e := Fintype.equivFin (BoundaryIndex k)
  refine ⟨Fintype.card (BoundaryIndex k), fun j => boundaryForm k (e.symm j),
    fun j => boundaryValue k (e.symm j), ?_, ?_⟩
  · intro j
    exact boundaryForm_ne_zero hk _
  · intro x hx
    apply F_eventually_constant hk
    apply regular_of_avoids_boundaries
    intro b
    simpa only [Equiv.symm_apply_apply] using hx (e b)

/-- The step function is Lebesgue measurable. -/
theorem measurable_F (k : ℕ) : Measurable (F k) := by
  unfold F
  apply (measurable_test k).comp
  have hc : Continuous (fun x : Fin k → ℝ => (k : ℝ) • x) := by fun_prop
  exact hc.measurable

/-- Every coordinate slice of the concrete witness has strictly positive
square integral. -/
theorem explicit_JAt_pos (i : Fin 10000) : 0 < JAt 9999 i := by
  have hsum : 0 < ∑ i : Fin 10000, JAt 9999 i := by
    have hm := mass_pos (k := 10000) (by norm_num)
    have : 0 < 4 * mass 10000 := by positivity
    exact this.trans explicit_scaled_margin
  rw [sum_JAt] at hsum
  have hj : 0 < firstJ 9999 := (mul_pos_iff_of_pos_left (K_pos 9999)).mp hsum
  simpa only [JAt_eq_firstJ] using hj

/-- Every step amplitude is at most one. -/
theorem amplitude_le_one (j : Fin 7) : amplitude j ≤ 1 := by
  fin_cases j <;> norm_num [amplitude, Real.rpow_neg, Real.rpow_natCast]

/-- On an active block, disjointness identifies the profile with that block's
amplitude. -/
theorem g_eq_amplitude_of_mem (j : Fin 7) {t : ℝ} (ht : t ∈ block j) :
    g t = amplitude j := by
  classical
  unfold g
  rw [Finset.sum_eq_single j]
  · simp [ht]
  · intro i hi hij
    have hn : t ∉ block i := by
      intro hi'
      exact Set.disjoint_left.mp (blocks_disjoint i j hij) hi' ht
    simp [hn]
  · simp

theorem g_le_one (t : ℝ) : g t ≤ 1 := by
  classical
  by_cases ht : ∃ j : Fin 7, t ∈ block j
  · obtain ⟨j, hj⟩ := ht
    rw [g_eq_amplitude_of_mem j hj]
    exact amplitude_le_one j
  · have hz : g t = 0 := by
      unfold g
      apply Finset.sum_eq_zero
      intro j hj
      have hn : t ∉ block j := fun h => ht ⟨j, h⟩
      simp [hn]
    rw [hz]
    norm_num

/-- The multidimensional test is nonnegative and bounded by one. -/
theorem F_bounds (k : ℕ) (x : Fin k → ℝ) : 0 ≤ F k x ∧ F k x ≤ 1 := by
  classical
  unfold F test
  split_ifs
  · exact ⟨Finset.prod_nonneg (fun i hi => g_nonneg _),
      Finset.prod_le_one (fun i hi => g_nonneg _) (fun i hi => g_le_one _)⟩
  · norm_num

/-- Consolidated explicit witness: unit-simplex support, pointwise bounded
and piecewise smooth away from finitely many null hyperplanes, positive
mass, and a quotient above four. -/
theorem explicit_certificate :
    Function.support (F 10000) ⊆ simplex 10000 ∧
    (∀ x, 0 ≤ F 10000 x ∧ F 10000 x ≤ 1) ∧
    (∀ᵐ x, Regular 10000 x ∧
      ∀ n : ℕ, ContDiffAt ℝ n (F 10000) x) ∧
    0 < mass 10000 ∧
    (4 : ℝ) < (∑ i : Fin 10000, JAt 9999 i) / mass 10000 := by
  refine ⟨support_F_subset_simplex (by norm_num), F_bounds 10000, ?_,
    mass_pos (by norm_num), explicit_scaled_ratio⟩
  filter_upwards [ae_regular (k := 10000) (by norm_num)] with x hx
  exact ⟨hx, fun n => F_contDiffAt_of_regular (by norm_num) hx n⟩


/-- Standard unit-cube mass functional for an arbitrary test. -/
noncomputable def unitMass (k : ℕ) (f : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ x in cube k, f x ^ 2

/-- Standard unit-cube squared slice functional for an arbitrary test. -/
noncomputable def unitSliceJ (m : ℕ) (f : (Fin (m + 1) → ℝ) → ℝ)
    (i : Fin (m + 1)) : ℝ :=
  ∫ x in cube m, (∫ t : ℝ in (0 : ℝ)..1, f (i.insertNth t x)) ^ 2

/-- An explicit 10,000-dimensional variational witness.  All integrals are
exactly over `[0,1]` coordinates; each slice and the denominator are
strictly positive.  The regularity class is stated explicitly as finite
proper-hyperplane piecewise constancy. -/
theorem exists_unit_simplex_witness :
    ∃ f : (Fin 10000 → ℝ) → ℝ,
      Measurable f ∧ FinitelyPiecewiseConstant f ∧
      Function.support f ⊆ simplex 10000 ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      0 < unitMass 10000 f ∧
      (∀ i : Fin 10000, 0 < unitSliceJ 9999 f i) ∧
      (13328 / 3175 : ℝ) ≤
        (∑ i : Fin 10000, unitSliceJ 9999 f i) / unitMass 10000 f := by
  have hi : unitMass 10000 (F 10000) = mass 10000 :=
    (mass_eq_integral_cube (k := 10000) (by norm_num)).symm
  have hj (i : Fin 10000) : unitSliceJ 9999 (F 10000) i = JAt 9999 i :=
    (JAt_eq_integral_cube 9999 i).symm
  refine ⟨F 10000, measurable_F 10000, F_finitely_piecewise_constant (by norm_num),
    support_F_subset_simplex (by norm_num), F_bounds 10000, ?_, ?_, ?_⟩
  · rw [hi]
    exact mass_pos (by norm_num)
  · intro i
    rw [hj]
    exact explicit_JAt_pos i
  · simp_rw [hj, hi]
    exact explicit_scaled_score_lower

#print axioms F_eventually_constant
#print axioms F_contDiffAt_of_regular
#print axioms sum_plane_null
#print axioms coordinate_plane_null
#print axioms ae_regular
#print axioms ae_F_hasFDerivAt_zero
#print axioms F_finitely_piecewise_constant
#print axioms measurable_F
#print axioms explicit_JAt_pos
#print axioms F_bounds
#print axioms explicit_certificate
#print axioms exists_unit_simplex_witness

end Maynard.PiecewiseTest

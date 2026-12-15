import Submission.Erdos975AggregateSmoothSieve975

/-!
# The regular-input contribution to Erdős 975

The finite divisor alternative is summed over inputs outside the two existing
exceptional sets.  Interchanging the finite sums turns divisor incidences into
periodic polynomial root counts.  Values truncated to zero are removed first:
their divisor count vanishes, while divisibility of zero alone would not imply
an integer polynomial congruence.
-/

open Polynomial Finset Filter
open scoped Topology ArithmeticFunction.sigma

namespace Erdos975RegularInput975

open Erdos975Landreau975 Erdos975WeightedSieve975
  Erdos975FiniteDivisor975 Erdos975SmoothPrimeBand975
  Erdos975FiniteSieveBridge975 Erdos975AggregateSmoothSieve975
  Erdos975RootMeanSieve975 Erdos975DivisorMoments975
  Erdos975ExceptionalSets975 Erdos975PowerDiscard975
  Erdos975PolynomialCutoff975

/-- Inputs outside both exceptional sets used in the finite divisor bridge. -/
noncomputable def regularInputs (f : ℤ[X]) (N : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 N) \ (sourceExceptionalInputs f N ∪
    manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1))

/-- Divisibility of a nonzero truncated value implies the integer congruence. -/
theorem rootPredicate_of_dvd_value (f : ℤ[X]) (q n : ℕ)
    (hv : value f n ≠ 0) (hd : q ∣ value f n) : rootPredicate f q n := by
  have hpos : 0 ≤ f.eval (n : ℤ) := by
    by_contra h
    have hle : f.eval (n : ℤ) ≤ 0 := by omega
    exact hv (by simpa only [value] using Int.toNat_of_nonpos hle)
  have hcast : ((value f n : ℕ) : ℤ) = f.eval (n : ℤ) :=
    Int.toNat_of_nonneg hpos
  change (q : ℤ) ∣ f.eval (n : ℤ)
  rw [← hcast]
  exact Int.natCast_dvd_natCast.mpr hd

/-- Interchange any finite divisor family with the input sum, and enlarge the
input side to all positive inputs up to `N`. -/
theorem divisor_family_sum_le_rootCounts (f : ℤ[X]) (N : ℕ)
    (S Q : Finset ℕ) (hS : S ⊆ Ioc 0 N)
    (hv : ∀ n ∈ S, value f n ≠ 0) :
    (∑ n ∈ S, ((Q.filter (fun q ↦ q ∣ value f n)).card : ℝ)) ≤
      ∑ q ∈ Q, rootCount f q N := by
  classical
  calc
    _ = ∑ n ∈ S, ∑ q ∈ Q, if q ∣ value f n then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      exact (Erdos975Periodic.sum_indicator (fun q ↦ q ∣ value f n) Q).symm
    _ = ∑ q ∈ Q, ∑ n ∈ S, if q ∣ value f n then (1 : ℝ) else 0 :=
      Finset.sum_comm
    _ ≤ ∑ q ∈ Q, ∑ n ∈ S, if rootPredicate f q n then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro q hq
      apply Finset.sum_le_sum
      intro n hn
      by_cases hd : q ∣ value f n
      · have hr := rootPredicate_of_dvd_value f q n (hv n hn) hd
        simp [hd, hr]
      · simp [hd]
        split_ifs <;> norm_num
    _ ≤ ∑ q ∈ Q, rootCount f q N := by
      apply Finset.sum_le_sum
      intro q hq
      unfold rootCount Erdos975Periodic.count
      apply Finset.sum_le_sum_of_subset_of_nonneg hS
      intro n hn hnS
      split_ifs <;> norm_num

/-- The small-divisor contribution is controlled by the unweighted root sum. -/
theorem smallDivisors_sum_le_rootCounts (f : ℤ[X]) (N : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Ioc 0 N) (hv : ∀ n ∈ S, value f n ≠ 0) :
    (∑ n ∈ S, ((smallDivisors N (value f n)).card : ℝ)) ≤
      ∑ q ∈ Ioc 0 N, rootCount f q N := by
  calc
    _ = ∑ n ∈ S, (((Ioc 0 N).filter (fun q ↦ q ∣ value f n)).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [smallDivisors_eq_interval_filter N (value f n) (hv n hn)]
    _ ≤ _ := divisor_family_sum_le_rootCounts f N S (Ioc 0 N) hS hv

/-- The corresponding interchange for an arbitrary finite family of bands
and nonnegative rank weight. -/
theorem bandedDivisors_sum_le_rootCounts (f : ℤ[X]) (N : ℕ) (S R : Finset ℕ)
    (T : ℕ → Finset ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hS : S ⊆ Ioc 0 N) (hv : ∀ n ∈ S, value f n ≠ 0) :
    (∑ n ∈ S, ∑ r ∈ R, D ^ r * ∑ t ∈ T r,
      ((bandedDivisors N r t (value f n)).card : ℝ)) ≤
    ∑ r ∈ R, D ^ r * ∑ t ∈ T r,
      ∑ q ∈ bandedSmoothFamily N r t, rootCount f q N := by
  classical
  calc
    _ = ∑ r ∈ R, D ^ r * ∑ t ∈ T r,
        ∑ n ∈ S, ((bandedDivisors N r t (value f n)).card : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r hr
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro r hr
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hD r)
      apply Finset.sum_le_sum
      intro t ht
      simpa only [bandedDivisors] using
        divisor_family_sum_le_rootCounts f N S (bandedSmoothFamily N r t) hS hv

/-- The finite bridge, summed over any regular subset, yields precisely the
small-modulus and banded root-count sums.  Inputs with truncated value zero
are removed from the divisor incidence argument because their `tau` is zero. -/
theorem sum_regular_le_rootCounts (f : ℤ[X]) (N : ℕ) (S : Finset ℕ)
    (hN : 2 ≤ N) (hL : 0 < sourcePrimeCountLimit N)
    (hS : S ⊆ Ioc 0 N)
    (hnotMany : ∀ n ∈ S,
      n ∉ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1))
    (hnotPower : ∀ n ∈ S, n ∉ sourceExceptionalInputs f N) :
    (∑ n ∈ S, (tau (value f n) : ℝ)) ≤
      (divisorConstant (coefficientPower f) : ℝ) *
        (∑ q ∈ Ioc 0 N, rootCount f q N) +
      ∑ r ∈ Icc 2 ⌊8 * sourcePrimeCountLimit N⌋₊,
        (divisorConstant (coefficientPower f) : ℝ) ^ r *
          ∑ t ∈ Icc 1 ⌊8 * sourcePrimeCountLimit N⌋₊,
            ∑ q ∈ bandedSmoothFamily N r t, rootCount f q N := by
  classical
  let S' := S.filter (fun n ↦ value f n ≠ 0)
  let R := Icc 2 ⌊8 * sourcePrimeCountLimit N⌋₊
  let T : ℕ → Finset ℕ := fun _ ↦ Icc 1 ⌊8 * sourcePrimeCountLimit N⌋₊
  let D : ℝ := (divisorConstant (coefficientPower f) : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hS'S : S' ⊆ S := Finset.filter_subset _ _
  have hS' : S' ⊆ Ioc 0 N := hS'S.trans hS
  have hv : ∀ n ∈ S', value f n ≠ 0 := by
    intro n hn
    exact (Finset.mem_filter.mp hn).2
  have hremove : (∑ n ∈ S', (tau (value f n) : ℝ)) =
      ∑ n ∈ S, (tau (value f n) : ℝ) := by
    dsimp only [S']
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hnzero : value f n = 0
    · simp [hnzero, tau]
    · simp [hnzero]
  have hpoint (n : ℕ) (hn : n ∈ S') :
      (tau (value f n) : ℝ) ≤ D * ((smallDivisors N (value f n)).card : ℝ) +
        ∑ r ∈ R, D ^ r * ∑ t ∈ T r,
          ((bandedDivisors N r t (value f n)).card : ℝ) := by
    have hb := polynomial_value_all_ranks_bound_outside_exceptions f N n hN
      (hS' hn) hL (hnotMany n (hS'S hn)) (hnotPower n (hS'S hn))
    dsimp [D, R, T]
    exact_mod_cast hb
  calc
    _ = ∑ n ∈ S', (tau (value f n) : ℝ) := hremove.symm
    _ ≤ ∑ n ∈ S', (D * ((smallDivisors N (value f n)).card : ℝ) +
        ∑ r ∈ R, D ^ r * ∑ t ∈ T r,
          ((bandedDivisors N r t (value f n)).card : ℝ)) :=
      Finset.sum_le_sum hpoint
    _ = D * (∑ n ∈ S', ((smallDivisors N (value f n)).card : ℝ)) +
        (∑ n ∈ S', ∑ r ∈ R, D ^ r * ∑ t ∈ T r,
          ((bandedDivisors N r t (value f n)).card : ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ D * (∑ q ∈ Ioc 0 N, rootCount f q N) +
        ∑ r ∈ R, D ^ r * ∑ t ∈ T r,
          ∑ q ∈ bandedSmoothFamily N r t, rootCount f q N :=
      add_le_add
        (mul_le_mul_of_nonneg_left (smallDivisors_sum_le_rootCounts f N S' hS' hv) hD)
        (bandedDivisors_sum_le_rootCounts f N S' R T D hD hS' hv)
    _ = _ := rfl

/-- Periodicity bounds the small-modulus root counts by the harmonic root
mass. -/
theorem small_rootCounts_le_harmonic (f : ℤ[X]) (N : ℕ) :
    (∑ q ∈ Ioc 0 N, rootCount f q N) ≤
      2 * (N : ℝ) * harmonicMass (rootNat f) N := by
  unfold harmonicMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  have hq0 := (Finset.mem_Ioc.mp hq).1
  have hqN := (Finset.mem_Ioc.mp hq).2
  have h := rootCount_le_density f q N hq0 hqN
  rw [rootNat_cast]
  calc
    rootCount f q N ≤ 2 * (N : ℝ) *
        Erdos975SourceAudit.polynomialRootCoeff f q / q := h
    _ = 2 * (N : ℝ) *
        (Erdos975SourceAudit.polynomialRootCoeff f q / q) := by ring

/-- The positive root mean makes the small-modulus contribution
`O_f(N log N)`. -/
theorem small_rootCounts_eventually (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (∑ q ∈ Ioc 0 N, rootCount f q N) ≤
        B * (N : ℝ) * Real.log (N : ℝ) := by
  obtain ⟨B, hB, hmean⟩ := rootNat_harmonic_eventual_bound f hfdeg hirr
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
        (eventually_ge_atTop 1)
  refine ⟨4 * B, by positivity, ?_⟩
  filter_upwards [hmean, hlog] with N hmeanN hlogN
  calc
    _ ≤ 2 * (N : ℝ) * harmonicMass (rootNat f) N :=
      small_rootCounts_le_harmonic f N
    _ ≤ 2 * (N : ℝ) * (B * (1 + Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hmeanN (by positivity)
    _ ≤ 2 * (N : ℝ) * (B * (2 * Real.log (N : ℝ))) := by
      gcongr
      linarith
    _ = (4 * B) * (N : ℝ) * Real.log (N : ℝ) := by ring

/-- Uniformly over all subsets avoiding the two source exceptional sets, the
regular contribution is `O_f(N log N)`.  The constant depends only on `f`. -/
theorem regular_subset_sum_eventually (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
      S ⊆ Ioc 0 N →
      (∀ n ∈ S,
        n ∉ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1)) →
      (∀ n ∈ S, n ∉ sourceExceptionalInputs f N) →
      (∑ n ∈ S, (tau (value f n) : ℝ)) ≤
        B * (N : ℝ) * Real.log (N : ℝ) := by
  obtain ⟨B₁, hB₁, hsmall⟩ := small_rootCounts_eventually f hfdeg hirr
  obtain ⟨B₂, hB₂, hband⟩ := source_banded_smooth_rootCounts_eventually f hfdeg hirr
  let D : ℝ := (divisorConstant (coefficientPower f) : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D * B₁ + B₂, by positivity, ?_⟩
  filter_upwards [hsmall, hband, sourcePrimeCountLimit_eventually_pos,
    eventually_ge_atTop (2 : ℕ)] with N hsmallN hbandN hL hN
  intro S hS hnotMany hnotPower
  calc
    _ ≤ D * (∑ q ∈ Ioc 0 N, rootCount f q N) +
        ∑ r ∈ Icc 2 ⌊8 * sourcePrimeCountLimit N⌋₊,
          D ^ r * ∑ t ∈ Icc 1 ⌊8 * sourcePrimeCountLimit N⌋₊,
            ∑ q ∈ bandedSmoothFamily N r t, rootCount f q N :=
      sum_regular_le_rootCounts f N S hN hL hS hnotMany hnotPower
    _ ≤ D * (B₁ * (N : ℝ) * Real.log (N : ℝ)) +
        B₂ * (N : ℝ) * Real.log (N : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hsmallN hD) hbandN
    _ = (D * B₁ + B₂) * (N : ℝ) * Real.log (N : ℝ) := by ring

/-- The regular inputs, defined by removing the two source exception sets,
contribute at most a constant multiple of `N log N` eventually. -/
theorem regular_input_sum_eventually (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ regularInputs f N, (tau (value f n) : ℝ)) ≤
        B * (N : ℝ) * Real.log (N : ℝ) := by
  obtain ⟨B, hB, h⟩ := regular_subset_sum_eventually f hfdeg hirr
  refine ⟨B, hB, ?_⟩
  filter_upwards [h] with N hN
  apply hN (regularInputs f N)
  · intro n hn
    exact (Finset.mem_sdiff.mp hn).1
  · intro n hn hm
    exact (Finset.mem_sdiff.mp hn).2 (Finset.mem_union_right _ hm)
  · intro n hn hp
    exact (Finset.mem_sdiff.mp hn).2 (Finset.mem_union_left _ hp)

/-- The same regular-input bound using the arithmetic-function notation for
`σ₀` and the natural floor of the polynomial value. -/
theorem regular_input_sum_sigma_eventually (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ regularInputs f N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) ≤
        B * (N : ℝ) * Real.log (N : ℝ) := by
  obtain ⟨B, hB, h⟩ := regular_input_sum_eventually f hfdeg hirr
  refine ⟨B, hB, ?_⟩
  filter_upwards [h] with N hN
  simpa [value, tau, Nat.floor_int, ArithmeticFunction.sigma_zero_apply] using hN

/-- An explicit natural-cutoff form of the regular-input upper bound. -/
theorem regular_input_sum_sigma_bound (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∃ B > (0 : ℝ), ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ n ∈ regularInputs f N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) ≤
        B * (N : ℝ) * Real.log (N : ℝ) := by
  obtain ⟨B, hB, h⟩ := regular_input_sum_sigma_eventually f hfdeg hirr
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h
  exact ⟨B, hB, N₀, hN₀⟩

/-- Any nonnegative weight on the full input interval is bounded by the sum
on the regular inputs plus the two exception-set sums.  The exception sets may
overlap, so this is an inequality rather than a partition into three sets. -/
theorem sum_interval_le_regular_add_exception_sums (f : ℤ[X]) (N : ℕ)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    (∑ n ∈ Ioc 0 N, w n) ≤
      (∑ n ∈ regularInputs f N, w n) +
      (∑ n ∈ sourceExceptionalInputs f N, w n) +
      ∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1), w n := by
  classical
  let I := Ioc 0 N
  let P := sourceExceptionalInputs f N
  let M := manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1)
  have hP : P ⊆ I :=
    Erdos975PowerExceptional975.largePowerInputs_subset f N _
  have hM : M ⊆ I := Finset.filter_subset _ _
  have hE : P ∪ M ⊆ I := Finset.union_subset hP hM
  have hpart : (∑ n ∈ regularInputs f N, w n) + (∑ n ∈ P ∪ M, w n) =
      ∑ n ∈ I, w n := by
    change (∑ n ∈ I \ (P ∪ M), w n) + _ = _
    exact Finset.sum_sdiff hE
  have hnonneg : 0 ≤ ∑ n ∈ P ∩ M, w n :=
    Finset.sum_nonneg (fun n _ ↦ hw n)
  have hunion : (∑ n ∈ P ∪ M, w n) ≤ (∑ n ∈ P, w n) + ∑ n ∈ M, w n := by
    have heq := Finset.sum_union_inter (s₁ := P) (s₂ := M) (f := w)
    linarith
  change (∑ n ∈ I, w n) ≤ (∑ n ∈ regularInputs f N, w n) +
    (∑ n ∈ P, w n) + ∑ n ∈ M, w n
  linarith

/-- An eventual bound for the full positive-input sum with the two exception
contributions left explicit, ready to combine with separate exception bounds. -/
theorem input_sum_le_exception_sums_eventually (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Ioc 0 N, (tau (value f n) : ℝ)) ≤
        B * (N : ℝ) * Real.log (N : ℝ) +
        (∑ n ∈ sourceExceptionalInputs f N, (tau (value f n) : ℝ)) +
        ∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
          (tau (value f n) : ℝ) := by
  obtain ⟨B, hB, h⟩ := regular_input_sum_eventually f hfdeg hirr
  refine ⟨B, hB, ?_⟩
  filter_upwards [h] with N hN
  have hsplit := sum_interval_le_regular_add_exception_sums f N
    (fun n ↦ (tau (value f n) : ℝ)) (by intro n; positivity)
  linarith

/-- The explicit-exception form in `σ₀` notation. -/
theorem input_sum_sigma_le_exception_sums_eventually (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Ioc 0 N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) ≤
        B * (N : ℝ) * Real.log (N : ℝ) +
        (∑ n ∈ sourceExceptionalInputs f N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) +
        ∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
          (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) := by
  obtain ⟨B, hB, h⟩ := input_sum_le_exception_sums_eventually f hfdeg hirr
  refine ⟨B, hB, ?_⟩
  filter_upwards [h] with N hN
  simpa [value, tau, Nat.floor_int, ArithmeticFunction.sigma_zero_apply] using hN

#print axioms rootPredicate_of_dvd_value
#print axioms divisor_family_sum_le_rootCounts
#print axioms sum_regular_le_rootCounts
#print axioms small_rootCounts_eventually
#print axioms regular_subset_sum_eventually
#print axioms regular_input_sum_eventually
#print axioms regular_input_sum_sigma_eventually
#print axioms regular_input_sum_sigma_bound
#print axioms sum_interval_le_regular_add_exception_sums
#print axioms input_sum_le_exception_sums_eventually
#print axioms input_sum_sigma_le_exception_sums_eventually

end Erdos975RegularInput975

import Submission.PolynomialCongruences

/-!
# From ordinary means to logarithmic means

For a real sequence `a`, write `partialSum a N = ∑ q ∈ Icc 1 N, a q` and
`harmonicSum a N = ∑ q ∈ Icc 1 N, a q / q`. Convergence of
`partialSum a N / N` to `κ` implies convergence of `harmonicSum a N / log N`
to `κ`, as well as an eventual linear bound on the partial sums. The analytic
result holds for signed sequences; nonnegativity is not needed.

The proof uses a finite Abel identity and preservation of little-o estimates
under summation with positive divergent weights. All identities include the
empty endpoint `N = 0`; cancellation of `log N` is only used for `N ≥ 2`.

The polynomial applications are conditional on the ordinary root-count mean.
This module does not import `Submission.Spec` or assert the full Erdős 975
asymptotic.
-/

open Filter Finset
open scoped Topology Asymptotics

namespace Erdos975.RootMean

/-- Partial sums starting at one; the value of `a 0` is irrelevant. -/
noncomputable def partialSum (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 N, a q

/-- Harmonic partial sums starting at one. -/
noncomputable def harmonicSum (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 N, a q / (q : ℝ)

@[simp] theorem partialSum_zero (a : ℕ → ℝ) : partialSum a 0 = 0 := by
  simp [partialSum]

@[simp] theorem harmonicSum_zero (a : ℕ → ℝ) : harmonicSum a 0 = 0 := by
  simp [harmonicSum]

theorem partialSum_succ (a : ℕ → ℝ) (N : ℕ) :
    partialSum a (N + 1) = partialSum a N + a (N + 1) :=
  Finset.sum_Icc_succ_top (Nat.succ_pos N) a

theorem harmonicSum_succ (a : ℕ → ℝ) (N : ℕ) :
    harmonicSum a (N + 1) = harmonicSum a N + a (N + 1) / ((N + 1 : ℕ) : ℝ) :=
  Finset.sum_Icc_succ_top (Nat.succ_pos N) (fun q => a q / (q : ℝ))

/-- Abel summation in terms of the ordinary means. It also holds at `N = 0`:
the sums are empty, and the real quotient `0 / 0` is zero. -/
theorem harmonicSum_eq_abel (a : ℕ → ℝ) (N : ℕ) :
    harmonicSum a N = partialSum a N / (N : ℝ) +
      ∑ q ∈ range N, (partialSum a q / (q : ℝ)) / ((q : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [harmonicSum_succ, partialSum_succ, Finset.sum_range_succ, ih]
    by_cases hN : N = 0
    · subst N
      simp
    · have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp
      ring

/-- The logarithms of the natural numbers tend to infinity. -/
theorem tendsto_log_nat_atTop :
    Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The usual harmonic numbers have leading term `log N`, using the elementary
bounds `log (N + 1) ≤ harmonic N ≤ 1 + log N`. -/
theorem harmonic_div_log_tendsto :
    Tendsto (fun N : ℕ => (harmonic N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 1) := by
  have hu : Tendsto (fun N : ℕ => (1 : ℝ) / Real.log (N : ℝ) + 1)
      atTop (𝓝 1) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop tendsto_log_nat_atTop).add_const (1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
    apply (le_div_iff₀ hlog).mpr
    rw [one_mul]
    calc
      Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) :=
        Real.log_le_log hNpos (by linarith)
      _ ≤ (harmonic N : ℝ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic N
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
    apply (div_le_iff₀ hlog).mpr
    have heq : ((1 : ℝ) / Real.log (N : ℝ) + 1) * Real.log (N : ℝ) =
        1 + Real.log (N : ℝ) := by
      field_simp
    rw [heq]
    exact harmonic_le_one_add_log N

private theorem sum_range_reciprocal_eq_harmonic (N : ℕ) :
    (∑ q ∈ range N, (1 : ℝ) / ((q : ℝ) + 1)) = (harmonic N : ℝ) := by
  simp [harmonic, one_div]

/-- A convergent sequence has the same logarithmically weighted mean. The
weights are `1 / (q + 1)` and the sum is over `q < N`. -/
theorem logarithmic_average_tendsto (u : ℕ → ℝ) (κ : ℝ)
    (hu : Tendsto u atTop (𝓝 κ)) :
    Tendsto (fun N : ℕ => (∑ q ∈ range N, u q / ((q : ℝ) + 1)) /
      Real.log (N : ℝ)) atTop (𝓝 κ) := by
  have hweights : Tendsto (fun N : ℕ =>
      (∑ q ∈ range N, (1 : ℝ) / ((q : ℝ) + 1)) / Real.log (N : ℝ))
      atTop (𝓝 1) := by
    simpa only [sum_range_reciprocal_eq_harmonic] using harmonic_div_log_tendsto
  have hzero : (fun q => u q - κ) =o[atTop] (fun _ => (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hu)
  have hweighted : (fun q : ℕ => (u q - κ) / ((q : ℝ) + 1)) =o[atTop]
      (fun q : ℕ => (1 : ℝ) / ((q : ℝ) + 1)) := by
    simpa only [div_eq_mul_inv, one_mul] using
      hzero.mul_isBigO (Asymptotics.isBigO_refl (fun q : ℕ => ((q : ℝ) + 1)⁻¹) atTop)
  have hsum := hweighted.sum_range (fun q => by positivity)
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hweightsO : (fun N : ℕ => ∑ q ∈ range N, (1 : ℝ) / ((q : ℝ) + 1))
      =O[atTop] (fun N : ℕ => Real.log (N : ℝ)) := by
    apply Asymptotics.isBigO_of_div_tendsto_nhds ?_ 1 hweights
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN hz
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
    exact (hlog.ne' hz).elim
  have herr := (hsum.trans_isBigO hweightsO).tendsto_div_nhds_zero
  have h := herr.add (hweights.const_mul κ)
  simp only [zero_add, mul_one] at h
  apply h.congr
  intro N
  have heq : (∑ q ∈ range N, (u q - κ) / ((q : ℝ) + 1)) =
      (∑ q ∈ range N, u q / ((q : ℝ) + 1)) -
        κ * ∑ q ∈ range N, (1 : ℝ) / ((q : ℝ) + 1) := by
    simp only [div_eq_mul_inv, sub_mul, Finset.sum_sub_distrib, one_mul, Finset.mul_sum]
  rw [heq]
  ring

/-- The Abelian theorem for ordinary and logarithmic means. It holds for
arbitrary real (possibly signed) sequences. -/
theorem harmonicSum_tendsto_of_mean (a : ℕ → ℝ) (κ : ℝ)
    (hmean : Tendsto (fun N : ℕ => partialSum a N / (N : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun N : ℕ => harmonicSum a N / Real.log (N : ℝ)) atTop (𝓝 κ) := by
  have h := (hmean.div_atTop tendsto_log_nat_atTop).add
    (logarithmic_average_tendsto (fun N : ℕ => partialSum a N / (N : ℝ)) κ hmean)
  simp only [zero_add] at h
  apply h.congr
  intro N
  rw [harmonicSum_eq_abel, add_div]

/-- A convergent ordinary mean gives an eventual absolute linear bound,
with positive constant `|κ| + 1`; no sign condition on `a` is needed. -/
theorem partialSum_eventually_abs_le_linear (a : ℕ → ℝ) (κ : ℝ)
    (hmean : Tendsto (fun N : ℕ => partialSum a N / (N : ℝ)) atTop (𝓝 κ)) :
    ∃ K > (0 : ℝ), ∀ᶠ N : ℕ in atTop, |partialSum a N| ≤ K * (N : ℝ) := by
  refine ⟨|κ| + 1, by positivity, ?_⟩
  filter_upwards [hmean.abs.eventually_lt_const (lt_add_one |κ|),
    eventually_ge_atTop (1 : ℕ)] with N hN hNpos
  have hNpos' : (0 : ℝ) < N := by exact_mod_cast hNpos
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))] at hN
  exact ((div_lt_iff₀ hNpos').mp hN).le

/-- In particular, convergence of the ordinary mean supplies the usual
one-sided eventual linear bound. -/
theorem partialSum_eventually_le_linear (a : ℕ → ℝ) (κ : ℝ)
    (hmean : Tendsto (fun N : ℕ => partialSum a N / (N : ℝ)) atTop (𝓝 κ)) :
    ∃ K > (0 : ℝ), ∀ᶠ N : ℕ in atTop, partialSum a N ≤ K * (N : ℝ) := by
  obtain ⟨K, hK, hbound⟩ := partialSum_eventually_abs_le_linear a κ hmean
  refine ⟨K, hK, hbound.mono fun N hN => ?_⟩
  exact (le_abs_self _).trans hN

/-- The linear estimate in Mathlib's asymptotic notation. -/
theorem partialSum_isBigO (a : ℕ → ℝ) (κ : ℝ)
    (hmean : Tendsto (fun N : ℕ => partialSum a N / (N : ℝ)) atTop (𝓝 κ)) :
    (partialSum a) =O[atTop] (fun N : ℕ => (N : ℝ)) := by
  obtain ⟨K, _, hbound⟩ := partialSum_eventually_abs_le_linear a κ hmean
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [hbound] with N hN
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))] using hN

/-- Nonnegative sequences can only have nonnegative ordinary means. -/
theorem mean_nonneg (a : ℕ → ℝ) (κ : ℝ) (ha : ∀ q : ℕ, 0 ≤ a q)
    (hmean : Tendsto (fun N : ℕ => partialSum a N / (N : ℝ)) atTop (𝓝 κ)) :
    0 ≤ κ := by
  apply ge_of_tendsto hmean
  exact Eventually.of_forall fun N =>
    div_nonneg (Finset.sum_nonneg fun q _ => ha q) (Nat.cast_nonneg N)

/-- The logarithmic-mean conclusion and a positive eventual linear bound,
both from the single ordinary-mean hypothesis. -/
theorem abelian (a : ℕ → ℝ) (κ : ℝ)
    (hmean : Tendsto (fun N : ℕ => partialSum a N / (N : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun N : ℕ => harmonicSum a N / Real.log (N : ℝ)) atTop (𝓝 κ) ∧
      ∃ K > (0 : ℝ), ∀ᶠ N : ℕ in atTop, partialSum a N ≤ K * (N : ℝ) :=
  ⟨harmonicSum_tendsto_of_mean a κ hmean, partialSum_eventually_le_linear a κ hmean⟩

section Polynomial

open PolynomialCongruences

/-- For every integer polynomial, an ordinary root-count mean implies the
same harmonic root-count mean. No sign or degree condition on `f` is needed. -/
theorem harmonicRootSum_tendsto_of_rootMean (f : Polynomial ℤ) (κ : ℝ)
    (hmean : Tendsto (fun N : ℕ => rootSum f N / (N : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun N : ℕ => harmonicRootSum f N / Real.log (N : ℝ))
      atTop (𝓝 κ) :=
  harmonicSum_tendsto_of_mean (fun q => (rootCount f q : ℝ)) κ hmean

/-- The root-sum `O(N)` hypothesis follows from its ordinary mean. -/
theorem rootSum_eventually_le_linear_of_rootMean (f : Polynomial ℤ) (κ : ℝ)
    (hmean : Tendsto (fun N : ℕ => rootSum f N / (N : ℝ)) atTop (𝓝 κ)) :
    ∃ K > (0 : ℝ), ∀ᶠ N : ℕ in atTop, rootSum f N ≤ K * (N : ℝ) :=
  partialSum_eventually_le_linear (fun q => (rootCount f q : ℝ)) κ hmean

/-- The root-sum estimate in asymptotic notation. -/
theorem rootSum_isBigO_of_rootMean (f : Polynomial ℤ) (κ : ℝ)
    (hmean : Tendsto (fun N : ℕ => rootSum f N / (N : ℝ)) atTop (𝓝 κ)) :
    (rootSum f) =O[atTop] (fun N : ℕ => (N : ℝ)) :=
  partialSum_isBigO (fun q => (rootCount f q : ℝ)) κ hmean

/-- Any finite ordinary root-count mean is nonnegative. -/
theorem rootMean_nonneg (f : Polynomial ℤ) (κ : ℝ)
    (hmean : Tendsto (fun N : ℕ => rootSum f N / (N : ℝ)) atTop (𝓝 κ)) :
    0 ≤ κ :=
  mean_nonneg (fun q => (rootCount f q : ℝ)) κ
    (fun q => Nat.cast_nonneg (rootCount f q)) hmean

/-- Both root-sum hypotheses used in the existing counting reduction follow
from the single ordinary root-count limit. This does not assert that limit. -/
theorem root_sums_of_rootMean (f : Polynomial ℤ) (κ : ℝ)
    (hmean : Tendsto (fun N : ℕ => rootSum f N / (N : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun N : ℕ => harmonicRootSum f N / Real.log (N : ℝ)) atTop (𝓝 κ) ∧
      ∃ K > (0 : ℝ), ∀ᶠ N : ℕ in atTop, rootSum f N ≤ K * (N : ℝ) :=
  abelian (fun q => (rootCount f q : ℝ)) κ hmean

/-- The small-divisor asymptotic now requires only eventual positivity and the
ordinary root-count mean: the harmonic mean and linear bound are conclusions,
not extra assumptions. Negative or zero values in a finite prefix are allowed. -/
theorem smallSum_tendsto_of_rootMean (f : Polynomial ℤ) (κ : ℝ)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ))
    (hmean : Tendsto (fun N : ℕ => rootSum f N / (N : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun N : ℕ =>
      DivisorReduction.smallSum (fun n => (f.eval (n : ℤ)).toNat) N /
        ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 κ) := by
  obtain ⟨K, _, hK⟩ := rootSum_eventually_le_linear_of_rootMean f κ hmean
  exact PolynomialCongruences.smallSum_tendsto_of_root_sums f K κ hpos hK
    (harmonicRootSum_tendsto_of_rootMean f κ hmean)

end Polynomial

end Erdos975.RootMean

import FormalConjecturesUtil
import Submission.IdentityCase

/-!
# From an ordinary mean to a logarithmic harmonic mean

For any real sequence `r`, convergence of
`(∑ n ∈ Icc 1 N, r n) / N` to `A` implies convergence of
`(∑ n ∈ Icc 1 N, r n / n) / log N` to the same `A`.
No sign assumptions on `r` or `A` are needed.

The proof is discrete Abel summation followed by the weighted-average
principle. The latter uses `Asymptotics.IsLittleO.sum_range`, whose proof
splits off a finite prefix and bounds the remaining error by epsilon times
the sum of the nonnegative weights. We also obtain a global absolute
linear bound for the partial sums, hence the eventual upper bound needed
alongside the harmonic limit in `PolynomialReduction`.
-/

open Filter
open scoped Topology

namespace Erdos975

/-- Discrete Abel summation, with the partial means as summands.
The `n = 0` summand on the right is zero, and the identity also holds at `N = 0`.
For positive `n`, the final summand is equivalently
`(∑ k ∈ Icc 1 n, r k) * (1 / n - 1 / (n + 1))`. -/
lemma sum_Icc_div_eq_partial_means (r : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, r n / (n : ℝ)) =
      (∑ n ∈ Finset.Icc 1 N, r n) / (N : ℝ) +
        ∑ n ∈ Finset.range N,
          ((∑ k ∈ Finset.Icc 1 n, r k) / (n : ℝ)) / ((n : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1),
      Finset.sum_range_succ, ih]
    by_cases hN : N = 0
    · subst N
      simp
    · have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN
      have hNR' : (N : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring

private lemma sum_range_one_div_eq_harmonic (N : ℕ) :
    (∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1)) = (harmonic N : ℝ) := by
  simp [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

/-- Harmonic weighting preserves the limit of a convergent real sequence.
The weights are `1 / (n + 1)` and the normalization is `log N`. -/
lemma tendsto_sum_range_div_nat_succ_div_log (u : ℕ → ℝ) (A : ℝ)
    (hu : Tendsto u atTop (𝓝 A)) :
    Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.range N, u n / ((n : ℝ) + 1)) /
        Real.log (N : ℝ)) atTop (𝓝 A) := by
  have hu0 : Tendsto (fun n ↦ u n - A) atTop (𝓝 0) := by
    simpa only [sub_self] using hu.sub_const A
  have herr : (fun n ↦ (u n - A) / ((n : ℝ) + 1)) =o[atTop]
      (fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
    simpa only [mul_one_div, one_mul] using
      ((Asymptotics.isLittleO_one_iff ℝ).2 hu0).mul_isBigO
        (Asymptotics.isBigO_refl (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop)
  have hsum := herr.sum_range (fun n ↦ by positivity)
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hratio : Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.range N, (u n - A) / ((n : ℝ) + 1)) /
        (harmonic N : ℝ)) atTop (𝓝 0) := by
    simpa only [sum_range_one_div_eq_harmonic] using hsum.tendsto_div_nhds_zero
  have herror : Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.range N, (u n - A) / ((n : ℝ) + 1)) /
        Real.log (N : ℝ)) atTop (𝓝 0) := by
    have hlim := hratio.mul tendsto_harmonic_div_log
    simp only [zero_mul] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hH : (harmonic N : ℝ) ≠ 0 := by
      exact_mod_cast (harmonic_pos (by omega : N ≠ 0)).ne'
    exact div_mul_div_cancel₀ hH
  have hlim : Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.range N, (u n - A) / ((n : ℝ) + 1)) / Real.log (N : ℝ) +
          A * ((harmonic N : ℝ) / Real.log (N : ℝ))) atTop (𝓝 A) := by
    simpa only [mul_one, zero_add] using
      herror.add (tendsto_harmonic_div_log.const_mul A)
  apply hlim.congr
  intro N
  rw [← mul_div_assoc, ← add_div, ← sum_range_one_div_eq_harmonic,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- **Ordinary mean implies logarithmic harmonic mean.**
Only convergence of the ordinary partial means is assumed; in particular,
this applies to signed sequences as well as to positive root counts. -/
theorem tendsto_sum_Icc_div_log_of_tendsto_sum_Icc_div (r : ℕ → ℝ) (A : ℝ)
    (hR : Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, r n) / (N : ℝ)) atTop (𝓝 A)) :
    Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, r n / (n : ℝ)) /
        Real.log (N : ℝ)) atTop (𝓝 A) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hweighted := tendsto_sum_range_div_nat_succ_div_log
    (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, r n) / (N : ℝ)) A hR
  have hlim := (hR.div_atTop hlog).add hweighted
  simp only [zero_add] at hlim
  apply hlim.congr
  intro N
  rw [← add_div, ← sum_Icc_div_eq_partial_means]

/-- A convergent ordinary mean gives a global absolute linear bound on the
partial sums. This includes both the finite initial segment and `N = 0`. -/
lemma exists_abs_sum_Icc_le_mul_of_tendsto (r : ℕ → ℝ) (A : ℝ)
    (hR : Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, r n) / (N : ℝ)) atTop (𝓝 A)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |∑ n ∈ Finset.Icc 1 N, r n| ≤ C * (N : ℝ) := by
  obtain ⟨C, hC⟩ := hR.abs.bddAbove_range
  have hbound (N : ℕ) : |(∑ n ∈ Finset.Icc 1 N, r n) / (N : ℝ)| ≤ C :=
    hC (Set.mem_range_self N)
  refine ⟨C, ?_, ?_⟩
  · simpa using hbound 0
  · intro N
    by_cases hN : N = 0
    · simp [hN]
    · have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have h := hbound N
      rw [abs_div, abs_of_pos hNR] at h
      exact (div_le_iff₀ hNR).mp h

/-- The eventual upper linear bound used in the small-divisor reduction. -/
lemma exists_eventually_sum_Icc_le_mul_of_tendsto (r : ℕ → ℝ) (A : ℝ)
    (hR : Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, r n) / (N : ℝ)) atTop (𝓝 A)) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Finset.Icc 1 N, r n) ≤ C * (N : ℝ) := by
  obtain ⟨C, _, hC⟩ := exists_abs_sum_Icc_le_mul_of_tendsto r A hR
  exact ⟨C, Eventually.of_forall fun N ↦ (le_abs_self _).trans (hC N)⟩

/-- The two consequences of an ordinary mean needed by `PolynomialReduction`,
with the same `Icc 1 N` convention as `residueHarmonicSum` and `residueSum`. -/
theorem harmonic_mean_and_linear_bound (r : ℕ → ℝ) (A : ℝ)
    (hR : Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, r n) / (N : ℝ)) atTop (𝓝 A)) :
    Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, r n / (n : ℝ)) /
        Real.log (N : ℝ)) atTop (𝓝 A) ∧
      ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
        (∑ n ∈ Finset.Icc 1 N, r n) ≤ C * (N : ℝ) :=
  ⟨tendsto_sum_Icc_div_log_of_tendsto_sum_Icc_div r A hR,
    exists_eventually_sum_Icc_le_mul_of_tendsto r A hR⟩

/-- The ordinary-to-harmonic mean theorem with the equivalent `Ioc 0 N`
convention, convenient for arithmetic-function summatory identities. -/
theorem tendsto_sum_Ioc_div_log_of_tendsto_sum_Ioc_div (r : ℕ → ℝ) (A : ℝ)
    (hR : Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Ioc 0 N, r n) / (N : ℝ)) atTop (𝓝 A)) :
    Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Ioc 0 N, r n / (n : ℝ)) /
        Real.log (N : ℝ)) atTop (𝓝 A) := by
  have hI (N : ℕ) : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  simp only [hI] at hR ⊢
  exact tendsto_sum_Icc_div_log_of_tendsto_sum_Icc_div r A hR

end Erdos975

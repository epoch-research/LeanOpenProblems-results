import Mathlib

/-!
Analytic transfer lemmas for a Dirichlet convolution with an absolutely summable
factor at s = 1. These lemmas concern general real arithmetic functions, with no
sign assumption. They do not assert that a polynomial root count has the required
convolution factor.
-/

open Filter Finset
open scoped Topology

namespace RootMean975

noncomputable def partialSum (a : ArithmeticFunction ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, a n

@[simp] lemma partialSum_nat (a : ArithmeticFunction ℝ) (N : ℕ) :
    partialSum a N = ∑ n ∈ Ioc 0 N, a n := by simp [partialSum]

@[simp] lemma partialSum_zero (a : ArithmeticFunction ℝ) : partialSum a 0 = 0 := by
  simp [partialSum]

lemma partialSum_eq_zero_of_lt_one (a : ArithmeticFunction ℝ) {x : ℝ} (hx : x < 1) :
    partialSum a x = 0 := by
  simp [partialSum, Nat.floor_eq_zero.mpr hx]

lemma partialSum_div_eq (a : ArithmeticFunction ℝ) (x : ℝ) :
    partialSum a x / x =
      ((∑ n ∈ Ioc 0 ⌊x⌋₊, a n) / (⌊x⌋₊ : ℝ)) * ((⌊x⌋₊ : ℝ) / x) := by
  by_cases hx : ⌊x⌋₊ = 0
  · simp [partialSum, hx]
  · simp only [partialSum]
    field_simp

/-- A normalized mean on natural cutoffs gives the same mean on real cutoffs. -/
theorem mean_real_of_mean_nat (a : ArithmeticFunction ℝ) {L : ℝ}
    (ha : Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, a n) / N) atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => partialSum a x / x) atTop (𝓝 L) := by
  simpa only [partialSum_div_eq, mul_one, Function.comp_apply] using
    (ha.comp tendsto_nat_floor_atTop).mul (tendsto_nat_floor_div_atTop (R := ℝ))

/-- A convergent normalized mean is globally bounded, including the finite initial range. -/
lemma partialSum_norm_le_of_mean (a : ArithmeticFunction ℝ) {L : ℝ}
    (ha : Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, a n) / N) atTop (𝓝 L)) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 0 ≤ x → ‖partialSum a x‖ ≤ C * x := by
  obtain ⟨C, hC, hb⟩ := (Metric.isBounded_range_of_tendsto _ ha).exists_pos_norm_le
  refine ⟨C, hC, fun x hx => ?_⟩
  have h := hb _ (Set.mem_range_self ⌊x⌋₊)
  have hn : ‖partialSum a x‖ ≤ C * (⌊x⌋₊ : ℝ) := by
    by_cases hz : ⌊x⌋₊ = 0
    · simp [partialSum, hz]
    · have hz' : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast Nat.pos_of_ne_zero hz
      simpa only [norm_div, Real.norm_natCast, partialSum] using
        (div_le_iff₀ hz').mp (by simpa only [norm_div, Real.norm_natCast] using h)
  exact hn.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx) hC.le)

lemma partialSum_div_norm_le (a : ArithmeticFunction ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ x : ℝ, 0 ≤ x → ‖partialSum a x‖ ≤ C * x)
    {x : ℝ} (hx : 0 ≤ x) : ‖partialSum a x / x‖ ≤ C := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using hC
  · rw [norm_div, Real.norm_of_nonneg hx.le, div_le_iff₀ hx]
    exact hb x hx.le

/-- Finite convolution, with the real cutoff handled exactly by floor division. -/
lemma partialSum_mul (h a : ArithmeticFunction ℝ) (x : ℝ) :
    partialSum (h * a) x = ∑ d ∈ Ioc 0 ⌊x⌋₊, h d * partialSum a (x / d) := by
  simp only [partialSum, Nat.floor_div_natCast]
  exact ArithmeticFunction.sum_Ioc_mul_eq_sum_sum h a ⌊x⌋₊

/-- The analytic core: convolution by `h` multiplies a linear mean by `∑ h(d)/d`.
Only absolute summability at 1 is required, not a half-plane or a power-saving error. -/
theorem mean_convolution (h a : ArithmeticFunction ℝ) {L : ℝ}
    (ha : Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, a n) / N) atTop (𝓝 L))
    (hh : Summable (fun d : ℕ => ‖h d / (d : ℝ)‖)) :
    Tendsto (fun x : ℝ => partialSum (h * a) x / x) atTop
      (𝓝 (L * ∑' d : ℕ, h d / (d : ℝ))) := by
  obtain ⟨C, hC, hb⟩ := partialSum_norm_le_of_mean a ha
  have hmean := mean_real_of_mean_nat a ha
  let F : ℝ → ℕ → ℝ := fun x d => (h d / (d : ℝ)) *
    (partialSum a (x / d) / (x / d))
  have hlim : ∀ d : ℕ, Tendsto (fun x => F x d) atTop (𝓝 ((h d / (d : ℝ)) * L)) := by
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [F, Nat.cast_zero, div_zero, zero_mul]
      exact tendsto_const_nhds
    · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      exact (hmean.comp (tendsto_id.atTop_div_const hd')).const_mul _
  have hbound : ∀ᶠ x : ℝ in atTop, ∀ d, ‖F x d‖ ≤ C * ‖h d / (d : ℝ)‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx d
    dsimp only [F]
    rw [norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left
      (partialSum_div_norm_le a hC.le hb (div_nonneg hx (Nat.cast_nonneg d))) (norm_nonneg _)
  have ht := tendsto_tsum_of_dominated_convergence (hh.mul_left C) hlim hbound
  have heq : (fun x : ℝ => ∑' d, F x d) =ᶠ[atTop]
      (fun x => partialSum (h * a) x / x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [tsum_eq_sum (s := Ioc 0 ⌊x⌋₊), partialSum_mul, sum_div]
    · apply sum_congr rfl
      intro d hd
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hd).1.ne'
      dsimp [F]
      field_simp
    · intro d hd
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · simp [F]
      · have hdx : x < d := by
          have hn : ⌊x⌋₊ < d := by simpa [mem_Ioc, hd0, not_le] using hd
          exact (Nat.floor_lt hx.le).mp hn
        have hz : partialSum a (x / d) = 0 :=
          partialSum_eq_zero_of_lt_one a ((div_lt_one (by exact_mod_cast hd0)).mpr hdx)
        simp [F, hz]
  have hsum : (∑' d : ℕ, (h d / (d : ℝ)) * L) = L * ∑' d : ℕ, h d / (d : ℝ) := by
    simpa only [mul_comm] using hh.of_norm.tsum_mul_left L
  rw [hsum] at ht
  exact ht.congr' heq

end RootMean975

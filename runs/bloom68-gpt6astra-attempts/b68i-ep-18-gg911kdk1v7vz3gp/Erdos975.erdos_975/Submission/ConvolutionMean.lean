import FormalConjecturesUtil

/-!
# Transfer of a mean through Dirichlet convolution

If the partial sums of a real arithmetic function `a` have mean `κ`, and
`∑ |b(n)| / n` converges, then the partial sums of `a * b` have mean
`κ * ∑ b(n) / n`. Neither arithmetic function needs to be nonnegative.

The proof uses a global linear bound on the absolute partial sums of `a`,
the summatory convolution identity, and Tannery's dominated convergence theorem.
-/

open Filter
open scoped Topology

namespace Erdos975

/-- Convergence of the normalized partial sums gives a global linear bound on
all partial sums, including the finite prefix and the zero index. -/
lemma exists_abs_sum_Ioc_le_mul_of_tendsto (a : ℕ → ℝ) (κ : ℝ)
    (ha : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ioc 0 N, a n) / (N : ℝ))
      atTop (𝓝 κ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, |∑ n ∈ Finset.Ioc 0 N, a n| ≤ C * (N : ℝ) := by
  -- `bddAbove_range` combines an eventual bound with the finite initial segment.
  obtain ⟨C, hC⟩ := ha.abs.bddAbove_range
  have hbound (N : ℕ) : |(∑ n ∈ Finset.Ioc 0 N, a n) / (N : ℝ)| ≤ C :=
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

/-- Write the normalized summatory convolution as an infinite sum. The summand
vanishes at `d = 0` and for `d > N`, so this is actually a finite sum. -/
lemma sum_Ioc_convolution_div_eq_tsum (a b : ArithmeticFunction ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, (a * b) n) / (N : ℝ) =
      ∑' d : ℕ, b d * (∑ n ∈ Finset.Ioc 0 (N / d), a n) / (N : ℝ) := by
  rw [mul_comm a b, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, Finset.sum_div]
  symm
  apply tsum_eq_sum
  intro d hd
  by_cases hd0 : d = 0
  · simp [hd0]
  · have hNd : N < d := by
      simp only [Finset.mem_Ioc] at hd
      omega
    simp [Nat.div_eq_of_lt hNd]

private lemma tendsto_sum_Ioc_nat_div_div (a : ℕ → ℝ) (κ : ℝ)
    (ha : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ioc 0 N, a n) / (N : ℝ))
      atTop (𝓝 κ)) (d : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ioc 0 (N / d), a n) / (N : ℝ))
      atTop (𝓝 (κ / (d : ℝ))) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have harg : Tendsto (fun N : ℕ ↦ N / d) atTop atTop :=
    Nat.tendsto_div_const_atTop hd.ne'
  have hscale : Tendsto (fun N : ℕ ↦ (N : ℝ) / (d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hdR
  have hratio : Tendsto (fun N : ℕ ↦ ((N / d : ℕ) : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / (d : ℝ))) := by
    have h := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hscale).div_const (d : ℝ)
    simpa only [Function.comp_def, Nat.floor_div_eq_div, div_div,
      div_mul_cancel₀ _ hdR.ne'] using h
  have hlim : Tendsto
      (fun N : ℕ ↦ ((∑ n ∈ Finset.Ioc 0 (N / d), a n) / ((N / d : ℕ) : ℝ)) *
        (((N / d : ℕ) : ℝ) / (N : ℝ))) atTop (𝓝 (κ / (d : ℝ))) := by
    simpa only [Function.comp_def, mul_one_div] using (ha.comp harg).mul hratio
  apply hlim.congr'
  filter_upwards [harg.eventually (eventually_ge_atTop (1 : ℕ))] with N hN
  have hq : ((N / d : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show N / d ≠ 0 by omega)
  exact div_mul_div_cancel₀ hq

/-- **Dirichlet-convolution mean theorem over the reals.** A convergent mean for
`a` transfers through convolution with `b` when `∑ |b(n)| / n` is summable.
There are no sign assumptions on `a`, `b`, or `κ`. -/
theorem tendsto_sum_Ioc_convolution_div (a b : ArithmeticFunction ℝ) (κ : ℝ)
    (ha : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ioc 0 N, a n) / (N : ℝ))
      atTop (𝓝 κ))
    (hb : Summable (fun n : ℕ ↦ |b n| / (n : ℝ))) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ioc 0 N, (a * b) n) / (N : ℝ))
      atTop (𝓝 (κ * ∑' n : ℕ, b n / (n : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_sum_Ioc_le_mul_of_tendsto a κ ha
  have hpoint (d : ℕ) :
      Tendsto (fun N : ℕ ↦ b d * (∑ n ∈ Finset.Ioc 0 (N / d), a n) / (N : ℝ))
        atTop (𝓝 (κ * (b d / (d : ℝ)))) := by
    by_cases hd : d = 0
    · simp [hd]
    · simpa only [← mul_div_assoc, mul_comm (b d) κ] using
        (tendsto_sum_Ioc_nat_div_div a κ ha d (Nat.pos_of_ne_zero hd)).const_mul (b d)
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ d : ℕ,
      ‖b d * (∑ n ∈ Finset.Ioc 0 (N / d), a n) / (N : ℝ)‖ ≤
        C * (|b d| / (d : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    intro d
    by_cases hd : d = 0
    · simp [hd]
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    calc
      ‖b d * (∑ n ∈ Finset.Ioc 0 (N / d), a n) / (N : ℝ)‖ =
          |b d| * |∑ n ∈ Finset.Ioc 0 (N / d), a n| / (N : ℝ) := by
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hNR]
      _ ≤ |b d| * (C * ((N / d : ℕ) : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _))
          hNR.le
      _ ≤ |b d| * (C * ((N : ℝ) / (d : ℝ))) / (N : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Nat.cast_div_le hC0)
            (abs_nonneg _)) hNR.le
      _ = C * (|b d| / (d : ℝ)) := by
        field_simp
  have hlim := tendsto_tsum_of_dominated_convergence (hb.mul_left C) hpoint hdom
  simpa only [← sum_Ioc_convolution_div_eq_tsum, tsum_mul_left] using hlim

end Erdos975

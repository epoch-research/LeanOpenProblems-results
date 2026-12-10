import Submission.GaussianRootArithmetic
import Submission.RootMeanConvolution

/-!
# The ordinary mean of `ζ * χ₄`

The mean is `π / 4`. We prove it by bounded character partial sums and finite
summation by parts, with a uniform tail bound for the hyperbola sum. This is
not an appeal to a converse of an Abelian theorem.
-/

noncomputable section

open Filter Finset ArithmeticFunction ZMod
open scoped Topology ArithmeticFunction.zeta

namespace Erdos975.PolynomialRootMean

/-- An interval sum with positive indices can be shifted to a range. -/
theorem sum_Ioc_eq_range_succ (a : ℕ → ℝ) (N : ℕ) :
    (∑ d ∈ Ioc 0 N, a d) = ∑ i ∈ range N, a (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Ioc_succ_top (Nat.zero_le _), sum_range_succ, ih]

theorem chiFour_even (n : ℕ) : chiFour (2 * n) = 0 := by
  rw [chiFour_mul, chiFour_two, zero_mul]

theorem chiFour_odd (n : ℕ) : chiFour (2 * n + 1) = (-1 : ℤ) ^ n := by
  rw [chiFour_apply, χ₄_eq_neg_one_pow (by omega), show (2 * n + 1) / 2 = n by omega]

/-- The mod-four character has partial sums in `{0,1}`. -/
theorem chiFour_sum_range (N : ℕ) :
    (∑ n ∈ range N, (chiFour n : ℝ)) = if N % 4 < 2 then 0 else 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, chiFour_apply, χ₄_nat_eq_if_mod_four]
    have h4 : N % 4 < 4 := Nat.mod_lt _ (by decide)
    have h2 : N % 2 = N % 4 % 2 := by omega
    rw [h2, Nat.add_mod]
    interval_cases h : N % 4 <;> norm_num [h]

theorem chiFour_sum_range_bound (N : ℕ) :
    |∑ n ∈ range N, (chiFour n : ℝ)| ≤ 1 := by
  rw [chiFour_sum_range]
  split_ifs <;> norm_num

theorem chiFour_sum_range_succ_bound (N : ℕ) :
    |∑ n ∈ range N, (chiFour (n + 1) : ℝ)| ≤ 1 := by
  have h := chiFour_sum_range_bound (N + 1)
  rwa [sum_range_succ', ArithmeticFunction.map_zero, Int.cast_zero, add_zero] at h

/-- A finite even partial sum is exactly a partial sum of Leibniz's series. -/
theorem chiFour_harmonic_two_mul (N : ℕ) :
    (∑ d ∈ range (2 * N), (chiFour d : ℝ) / d) =
      ∑ i ∈ range N, (-1 : ℝ) ^ i / (2 * i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, show 2 * N + 2 = (2 * N + 1) + 1 by omega,
      sum_range_succ, sum_range_succ, ih, sum_range_succ,
      chiFour_even, chiFour_odd]
    simp

/-- All partial sums of `χ₄(n)/n` converge to `π/4`. -/
theorem chiFour_harmonic_tendsto :
    Tendsto (fun N : ℕ => ∑ i ∈ range N, (chiFour (i + 1) : ℝ) / (i + 1 : ℕ))
      atTop (𝓝 (Real.pi / 4)) := by
  have heq (N : ℕ) : (∑ d ∈ range N, (chiFour d : ℝ) / d) =
      ∑ i ∈ range (N / 2), (-1 : ℝ) ^ i / (2 * i + 1) := by
    have h := Nat.mod_lt N (by decide : 0 < 2)
    rcases (show N % 2 = 0 ∨ N % 2 = 1 by omega) with hN | hN
    · rw [show N = 2 * (N / 2) by omega]
      simpa using chiFour_harmonic_two_mul (N / 2)
    · have hh : N = 2 * (N / 2) + 1 := by omega
      conv_lhs => rw [hh, sum_range_succ, chiFour_even, Int.cast_zero, zero_div, add_zero]
      exact chiFour_harmonic_two_mul (N / 2)
  have h := Real.tendsto_sum_pi_div_four.comp
    ((Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0)).comp (tendsto_add_atTop_nat 1))
  apply h.congr
  intro N
  simp only [Function.comp_apply]
  rw [← heq (N + 1), sum_range_succ']
  simp

/-- Finite Dirichlet-test bound. The weight is nonnegative and decreasing;
the bound only depends on the first weight, not on the length of the interval. -/
theorem abs_sum_Ico_mul_le (z w : ℕ → ℝ) (B : ℝ)
    (hz : ∀ n, |∑ i ∈ range n, z i| ≤ B)
    (hw : Antitone w) (hw0 : ∀ n, 0 ≤ w n) {m n : ℕ} (hmn : m ≤ n) :
    |∑ i ∈ Ico m n, w i * z i| ≤ 2 * B * w m := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hz 0)
  rcases hmn.eq_or_lt with rfl | hmn
  · simp only [Ico_self, sum_empty, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hB) (hw0 _)
  have hid := Finset.sum_Ico_by_parts w z hmn
  simp only [smul_eq_mul] at hid
  rw [hid]
  have hterm (i : ℕ) :
      |(w (i + 1) - w i) * ∑ j ∈ range (i + 1), z j| ≤
        B * (w i - w (i + 1)) := by
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (hw (Nat.le_succ _)))]
    have hh := mul_le_mul_of_nonneg_left (hz (i + 1))
      (sub_nonneg.mpr (hw (Nat.le_succ i)))
    nlinarith
  have hs : |∑ i ∈ Ico m (n - 1),
      (w (i + 1) - w i) * ∑ j ∈ range (i + 1), z j| ≤
        B * (w m - w (n - 1)) := by
    calc
      _ ≤ ∑ i ∈ Ico m (n - 1),
          |(w (i + 1) - w i) * ∑ j ∈ range (i + 1), z j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Ico m (n - 1), B * (w i - w (i + 1)) :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = B * (w m - w (n - 1)) := by
        rw [← Finset.mul_sum]
        congr 1
        have hh := Finset.sum_Ico_sub (fun i => -w i) (by omega : m ≤ n - 1)
        simpa only [neg_sub_neg] using hh
  have hleft : |w (n - 1) * ∑ i ∈ range n, z i| ≤ w (n - 1) * B := by
    rw [abs_mul, abs_of_nonneg (hw0 _)]
    exact mul_le_mul_of_nonneg_left (hz n) (hw0 _)
  have hright : |w m * ∑ i ∈ range m, z i| ≤ w m * B := by
    rw [abs_mul, abs_of_nonneg (hw0 _)]
    exact mul_le_mul_of_nonneg_left (hz m) (hw0 _)
  calc
    _ ≤ |w (n - 1) * ∑ i ∈ range n, z i - w m * ∑ i ∈ range m, z i| +
        |∑ i ∈ Ico m (n - 1), (w (i + 1) - w i) * ∑ j ∈ range (i + 1), z j| :=
      abs_sub _ _
    _ ≤ (|w (n - 1) * ∑ i ∈ range n, z i| + |w m * ∑ i ∈ range m, z i|) +
        B * (w m - w (n - 1)) := add_le_add (abs_sub _ _) hs
    _ ≤ (w (n - 1) * B + w m * B) + B * (w m - w (n - 1)) := by gcongr
    _ = 2 * B * w m := by ring

/-- Uniform tail control for the normalized hyperbola sum. -/
theorem chiFour_hyperbola_tail (M N : ℕ) (hMN : M ≤ N) :
    |(∑ i ∈ range N, (chiFour (i + 1) : ℝ) * ((N / (i + 1) : ℕ) : ℝ) / N) -
      (∑ i ∈ range M, (chiFour (i + 1) : ℝ) * ((N / (i + 1) : ℕ) : ℝ) / N)| ≤
        2 / ((M : ℝ) + 1) := by
  by_cases hN : N = 0
  · simp [hN]; positivity
  have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  let w : ℕ → ℝ := fun i => ((N / (i + 1) : ℕ) : ℝ) / N
  have hw : Antitone w := by
    intro i j hij
    apply div_le_div_of_nonneg_right _ hNp.le
    exact_mod_cast Nat.div_le_div_left (Nat.add_le_add_right hij 1) (Nat.succ_pos _)
  have h := abs_sum_Ico_mul_le (fun i => (chiFour (i + 1) : ℝ)) w 1
    chiFour_sum_range_succ_bound hw (fun i => by dsimp [w]; positivity) hMN
  have hq : w M ≤ 1 / ((M : ℝ) + 1) := by
    dsimp [w]
    apply (div_le_iff₀ hNp).mpr
    rw [one_div, mul_comm]
    apply (le_div_iff₀ (by positivity : 0 < (M : ℝ) + 1)).mpr
    exact_mod_cast Nat.div_mul_le_self N (M + 1)
  have heq := Finset.sum_range_add_sum_Ico
    (fun i => w i * (chiFour (i + 1) : ℝ)) hMN
  have hid : (∑ i ∈ range N,
      (chiFour (i + 1) : ℝ) * ((N / (i + 1) : ℕ) : ℝ) / N) -
      (∑ i ∈ range M, (chiFour (i + 1) : ℝ) * ((N / (i + 1) : ℕ) : ℝ) / N) =
        ∑ i ∈ Ico M N, w i * (chiFour (i + 1) : ℝ) := by
    have hh (i : ℕ) : (chiFour (i + 1) : ℝ) * ((N / (i + 1) : ℕ) : ℝ) / N =
        w i * (chiFour (i + 1) : ℝ) := by dsimp [w]; ring
    simp_rw [hh]
    linarith
  rw [hid]
  exact h.trans (by
    simpa only [mul_one, mul_one_div] using
      mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 2))

/-- The ordinary mean of the Gaussian ideal-coefficient convolution is `π/4`. -/
theorem mean_chiFour_mul_zeta :
    Tendsto (fun N : ℕ =>
      summatory ((chiFour : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) :
        ArithmeticFunction ℝ) N / (N : ℝ)) atTop (𝓝 (Real.pi / 4)) := by
  have hfinite (M : ℕ) :
      Tendsto (fun N : ℕ => ∑ i ∈ range M,
        (chiFour (i + 1) : ℝ) * ((N / (i + 1) : ℕ) : ℝ) / N) atTop
          (𝓝 (∑ i ∈ range M, (chiFour (i + 1) : ℝ) / (i + 1 : ℕ))) := by
    apply tendsto_finsetSum
    intro i _
    simpa only [div_eq_mul_inv, mul_assoc] using
      (tendsto_nat_div_div (i + 1)).const_mul (chiFour (i + 1) : ℝ)
  have hsmall : Tendsto (fun M : ℕ => 2 / ((M : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero, mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have hid (N : ℕ) :
      summatory ((chiFour : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) :
        ArithmeticFunction ℝ) N / (N : ℝ) =
      ∑ i ∈ range N, (chiFour (i + 1) : ℝ) * ((N / (i + 1) : ℕ) : ℝ) / N := by
    rw [summatory, ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum, Finset.sum_div,
      sum_Ioc_eq_range_succ]
    rfl
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM₁, hM₂⟩ := ((Metric.tendsto_nhds.mp chiFour_harmonic_tendsto
    (ε / 3) (by positivity)).and
      (hsmall.eventually_lt_const (show 0 < ε / 3 by positivity))).exists
  filter_upwards [Metric.tendsto_nhds.mp (hfinite M) (ε / 3) (by positivity),
    eventually_ge_atTop M] with N hN hMN
  rw [hid, Real.dist_eq]
  rw [Real.dist_eq] at hM₁ hN
  have ht := chiFour_hyperbola_tail M N hMN
  calc
    _ ≤ |(∑ i ∈ range N, (chiFour (i + 1) : ℝ) * ((N / (i + 1) : ℕ) : ℝ) / N) -
          (∑ i ∈ range M, (chiFour (i + 1) : ℝ) * ((N / (i + 1) : ℕ) : ℝ) / N)| +
        |(∑ i ∈ range M, (chiFour (i + 1) : ℝ) * ((N / (i + 1) : ℕ) : ℝ) / N) -
          ∑ i ∈ range M, (chiFour (i + 1) : ℝ) / (i + 1 : ℕ)| +
        |(∑ i ∈ range M, (chiFour (i + 1) : ℝ) / (i + 1 : ℕ)) - Real.pi / 4| := by
          have hthree (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |c - d| := by
            linarith [abs_sub_le a b d, abs_sub_le b c d]
          exact hthree _ _ _ _
    _ < ε := by linarith

end Erdos975.PolynomialRootMean

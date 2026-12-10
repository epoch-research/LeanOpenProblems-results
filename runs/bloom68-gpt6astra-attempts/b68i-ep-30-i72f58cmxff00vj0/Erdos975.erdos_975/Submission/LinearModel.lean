import FormalConjecturesUtil

/-!
# The monic linear model for the divisor summatory function

An elementary harmonic-sum proof, independent of `Submission/Spec.lean`.
The value at zero is Mathlib's convention `σ 0 0 = 0`.
-/

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology

namespace Linear975

/-- The sum in the problem, including its natural-floor convention. -/
noncomputable def S (f : ℤ[X]) (x : ℝ) : ℝ :=
  ∑ n ≤ ⌊x⌋₊, σ 0 ⌊f.eval ↑n⌋₊

/-- The ordinary divisor summatory function at a natural cutoff. -/
noncomputable def divisorSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 N, (σ 0 n : ℝ)

lemma divisorSum_eq_sum_Iic (N : ℕ) :
    divisorSum N = ∑ n ≤ N, (σ 0 n : ℝ) := by
  unfold divisorSum
  apply Finset.sum_subset
  · intro n hn
    exact Finset.mem_Iic.mpr (Finset.mem_Ioc.mp hn).2
  · intro n hn hn'
    have : n = 0 := by
      simp only [Finset.mem_Iic, Finset.mem_Ioc, not_and, not_le] at hn hn'
      omega
    subst n
    simp

lemma divisorSum_eq_sum_range (N : ℕ) :
    divisorSum N = ∑ n ∈ Finset.range (N + 1), (σ 0 n : ℝ) := by
  rw [Nat.range_succ_eq_Iic, divisorSum_eq_sum_Iic]

lemma S_X (x : ℝ) : S (X : ℤ[X]) x = divisorSum ⌊x⌋₊ := by
  simp [S, divisorSum_eq_sum_Iic]

/-- Counting pairs of positive integers with product at most `N`. -/
lemma divisorSum_eq_sum_div (N : ℕ) :
    divisorSum N = ∑ n ∈ Finset.Ioc 0 N, ((N / n : ℕ) : ℝ) := by
  unfold divisorSum
  exact_mod_cast ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div N

lemma sum_real_div_eq_mul_harmonic (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, (N : ℝ) / n) = N * (harmonic N : ℝ) := by
  have hI : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hI, harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv]

/-- Each integer quotient differs from the real quotient by less than one. -/
lemma divisorSum_bounds (N : ℕ) :
    (N : ℝ) * ((harmonic N : ℝ) - 1) ≤ divisorSum N ∧
      divisorSum N ≤ (N : ℝ) * (harmonic N : ℝ) := by
  rw [divisorSum_eq_sum_div]
  constructor
  · calc
      (N : ℝ) * ((harmonic N : ℝ) - 1) =
          ∑ n ∈ Finset.Ioc 0 N, ((N : ℝ) / n - 1) := by
        rw [Finset.sum_sub_distrib, sum_real_div_eq_mul_harmonic]
        simp [mul_sub]
      _ ≤ ∑ n ∈ Finset.Ioc 0 N, ((N / n : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have h := Nat.lt_floor_add_one ((N : ℝ) / n)
        rw [Nat.floor_div_eq_div] at h
        linarith
  · calc
      (∑ n ∈ Finset.Ioc 0 N, ((N / n : ℕ) : ℝ)) ≤
          ∑ n ∈ Finset.Ioc 0 N, (N : ℝ) / n := by
        exact Finset.sum_le_sum fun _ _ ↦ Nat.cast_div_le
      _ = (N : ℝ) * (harmonic N : ℝ) := sum_real_div_eq_mul_harmonic N

/-- The harmonic estimates also control the floor for every real `x ≥ 1`. -/
lemma S_X_bounds {x : ℝ} (hx : 1 ≤ x) :
    (⌊x⌋₊ : ℝ) * (log x - 1) ≤ S (X : ℤ[X]) x ∧
      S (X : ℤ[X]) x ≤ (⌊x⌋₊ : ℝ) * (1 + log x) := by
  rw [S_X]
  constructor
  · exact (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (log_le_harmonic_floor x (zero_le_one.trans hx)) 1)
      (Nat.cast_nonneg _)).trans (divisorSum_bounds ⌊x⌋₊).1
  · exact (divisorSum_bounds ⌊x⌋₊).2.trans
      (mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log x hx) (Nat.cast_nonneg _))

/-- The divisor summatory asymptotic, with the exact real-floor convention in `S`. -/
theorem tendsto_S_X :
    Tendsto (fun x : ℝ ↦ S (X : ℤ[X]) x / (x * log x)) atTop (𝓝 1) := by
  have hi : Tendsto (fun x : ℝ ↦ 1 / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hl : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x * (1 - 1 / log x)) atTop (𝓝 1) := by
    simpa using tendsto_nat_floor_div_atTop.mul (tendsto_const_nhds.sub hi)
  have hu : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x * (1 + 1 / log x)) atTop (𝓝 1) := by
    simpa using tendsto_nat_floor_div_atTop.mul (tendsto_const_nhds.add hi)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hlog : 0 < log x := Real.log_pos hx
    calc
      (⌊x⌋₊ : ℝ) / x * (1 - 1 / log x) =
          (⌊x⌋₊ : ℝ) * (log x - 1) / (x * log x) := by
        field_simp
      _ ≤ S (X : ℤ[X]) x / (x * log x) :=
        div_le_div_of_nonneg_right (S_X_bounds hx.le).1 (mul_nonneg hx0.le hlog.le)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hlog : 0 < log x := Real.log_pos hx
    calc
      S (X : ℤ[X]) x / (x * log x) ≤
          (⌊x⌋₊ : ℝ) * (1 + log x) / (x * log x) :=
        div_le_div_of_nonneg_right (S_X_bounds hx.le).2 (mul_nonneg hx0.le hlog.le)
      _ = (⌊x⌋₊ : ℝ) / x * (1 + 1 / log x) := by
        field_simp
        ring

/-- The corresponding natural-cutoff formulation. -/
theorem tendsto_divisorSum :
    Tendsto (fun N : ℕ ↦ divisorSum N / ((N : ℝ) * log N)) atTop (𝓝 1) := by
  simpa only [Function.comp_def, S_X, Nat.floor_natCast] using
    tendsto_S_X.comp (tendsto_natCast_atTop_atTop (R := ℝ))

/-- Deleting a fixed initial segment of the ordinary divisor sum. -/
lemma sum_sigma_shift (N k : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (σ 0 (n + k) : ℝ)) =
      (∑ n ∈ Finset.range (N + k + 1), (σ 0 n : ℝ)) -
        ∑ n ∈ Finset.range k, (σ 0 n : ℝ) := by
  have h := Finset.sum_range_add (fun n ↦ (σ 0 n : ℝ)) k (N + 1)
  have h' : k + (N + 1) = N + k + 1 := by omega
  rw [h'] at h
  simpa [Nat.add_comm] using
    (eq_sub_iff_add_eq.mpr (by simpa [add_comm] using h.symm))

/-- Negative arguments are sent to zero by the natural-floor convention. -/
lemma sum_sigma_sub (N k : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (σ 0 (n - k) : ℝ)) =
      ∑ n ∈ Finset.range (N - k + 1), (σ 0 n : ℝ) := by
  by_cases h : k ≤ N
  · have hsplit : N + 1 = k + (N - k + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hzero : (∑ n ∈ Finset.range k, (σ 0 (n - k) : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hnk : n ≤ k := (Finset.mem_range.mp hn).le
      simp [Nat.sub_eq_zero_of_le hnk]
    rw [hzero, zero_add]
    simp
  · have hNk : N < k := by omega
    rw [Nat.sub_eq_zero_of_le hNk.le]
    simp only [zero_add, Finset.sum_range_one, ArithmeticFunction.map_zero, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro n hn
    have hnk : n ≤ k := by have := Finset.mem_range.mp hn; omega
    simp [Nat.sub_eq_zero_of_le hnk]

lemma S_X_add_C_nat (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    S (X + C (k : ℤ)) x = S (X : ℤ[X]) (x + k) -
      ∑ n ∈ Finset.range k, (σ 0 n : ℝ) := by
  rw [S_X, Nat.floor_add_natCast hx, divisorSum_eq_sum_range]
  simp only [S, eval_add, eval_X, eval_C, ← Nat.cast_add, Nat.floor_natCast]
  rw [← Nat.range_succ_eq_Iic]
  exact sum_sigma_shift ⌊x⌋₊ k

lemma S_X_add_C_neg_nat (k : ℕ) (x : ℝ) :
    S (X + C (-(k : ℤ))) x = S (X : ℤ[X]) (x - k) := by
  rw [S_X, Nat.floor_sub_natCast, divisorSum_eq_sum_range]
  simp only [S, eval_add, eval_X, eval_C, ← sub_eq_add_neg,
    Nat.floor_sub_natCast, Nat.floor_natCast]
  rw [← Nat.range_succ_eq_Iic]
  exact sum_sigma_sub ⌊x⌋₊ k

/-- A fixed real translation of the cutoff does not change the normalization. -/
lemma tendsto_S_X_shift (c : ℝ) :
    Tendsto (fun x : ℝ ↦ S (X : ℤ[X]) (x + c) / (x * log x)) atTop (𝓝 1) := by
  have hshift : Tendsto (fun x : ℝ ↦ x + c) atTop atTop :=
    tendsto_atTop_add_const_right atTop c tendsto_id
  have hlinear : Tendsto (fun x : ℝ ↦ (x + c) / x) atTop (𝓝 1) := by
    have hc : Tendsto (fun x : ℝ ↦ c / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have ht : Tendsto (fun x : ℝ ↦ 1 + c / x) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hc
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp
  have hlog : Tendsto (fun x : ℝ ↦ log (x + c) / log x) atTop (𝓝 1) := by
    have ht : Tendsto (fun x : ℝ ↦ 1 + (log (x + c) - log x) / log x)
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        ((Real.tendsto_log_comp_add_sub_log c).div_atTop Real.tendsto_log_atTop)
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog0 : 0 < log x := Real.log_pos hx
    field_simp
    ring
  have ht : Tendsto (fun x : ℝ ↦
      S (X : ℤ[X]) (x + c) / ((x + c) * log (x + c)) *
        ((x + c) / x * (log (x + c) / log x))) atTop (𝓝 1) := by
    simpa using (tendsto_S_X.comp hshift).mul (hlinear.mul hlog)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_gt_atTop (1 - c)] with x hx hxc
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog0 : 0 < log x := Real.log_pos hx
  have hxc0 : 0 < x + c := by linarith
  have hlogc0 : 0 < log (x + c) := Real.log_pos (by linarith)
  field_simp

/-- Every integer translate of `X` has the same leading constant, namely one. -/
theorem tendsto_S_X_add_C (b : ℤ) :
    Tendsto (fun x : ℝ ↦ S (X + C b) x / (x * log x)) atTop (𝓝 1) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg b
  · have hc : Tendsto (fun x : ℝ ↦
        (∑ n ∈ Finset.range k, (σ 0 n : ℝ)) / (x * log x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop)
    have ht : Tendsto (fun x : ℝ ↦
        (S (X : ℤ[X]) (x + k) - ∑ n ∈ Finset.range k, (σ 0 n : ℝ)) /
          (x * log x)) atTop (𝓝 1) := by
      simpa only [sub_div, sub_zero] using (tendsto_S_X_shift (k : ℝ)).sub hc
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [S_X_add_C_nat k hx]
  · simpa only [S_X_add_C_neg_nat, sub_eq_add_neg] using tendsto_S_X_shift (-(k : ℝ))

/-- Equivalent formulation for an arbitrary monic polynomial of degree one. -/
theorem tendsto_S_monic_linear (f : ℤ[X]) (hf : f.Monic) (hdeg : f.natDegree = 1) :
    Tendsto (fun x : ℝ ↦ S f x / (x * log x)) atTop (𝓝 1) := by
  rw [hf.eq_X_add_C hdeg]
  exact tendsto_S_X_add_C (f.coeff 0)

end Linear975

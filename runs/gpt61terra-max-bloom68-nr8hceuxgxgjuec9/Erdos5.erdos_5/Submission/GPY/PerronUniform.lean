import Submission.GPY.PerronWeights

/-!
# Uniform half-integer Perron truncation

The explicit error series is bounded uniformly in all coefficients dominated
by von Mangoldt.  The line is `1 + 1/(1 + log(N+1))`, and the cutoff is the
half-integer `N + 1/2`.  No zero-free region or prime number theorem is used.
-/

open Complex Real Set Filter MeasureTheory Finset
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 8000000
namespace GPY.PerronUniform
open GPY.PerronHalf GPY.PerronError GPY.PerronZetaBound GPY.PerronWeights GPY.ScaleBounds

/-- The half-integer cutoff is bounded by the next integer. -/
theorem halfCutoff_le_succ (N : ℕ) : halfCutoff N ≤ ((N + 1 : ℕ) : ℝ) := by
  simp only [halfCutoff, Nat.cast_add, Nat.cast_one]
  linarith

/-- The slightly shifted real power costs at most the constant `e`. -/
theorem halfCutoff_rpow_le (N : ℕ) :
    halfCutoff N ^ (1 + (logScale (N + 1))⁻¹) ≤
      Real.exp 1 * ((N + 1 : ℕ) : ℝ) := by
  let x := halfCutoff N
  let T : ℝ := (N + 1 : ℕ)
  let L := logScale (N + 1)
  have hx : 0 < x := halfCutoff_pos N
  have hT : 1 ≤ T := by dsimp [T]; push_cast; have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hxT : x ≤ T := halfCutoff_le_succ N
  have hL : 1 ≤ L := logScale_ge_one (N + 1)
  have hLp : 0 < L := by linarith
  have hlog : Real.log x ≤ Real.log T := Real.log_le_log hx hxT
  have hlogL : Real.log x ≤ L := by
    dsimp [L, logScale, T] at *
    linarith
  have hexp : Real.log x * L⁻¹ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hlogL (inv_nonneg.mpr hLp.le)
    have heq : L * L⁻¹ = 1 := mul_inv_cancel₀ hLp.ne'
    linarith
  have hp : x ^ (1 + L⁻¹) = x * Real.exp (Real.log x * L⁻¹) := by
    rw [Real.rpow_add hx, Real.rpow_one, Real.rpow_def_of_pos hx]
  rw [hp]
  calc
    _ ≤ x * Real.exp 1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hx.le
    _ ≤ T * Real.exp 1 := mul_le_mul_of_nonneg_right hxT (Real.exp_pos 1).le
    _ = _ := by ring

/-- The logarithm in the local harmonic term is controlled by the same
logarithmic scale. -/
theorem log_twice_halfCutoff_le (N : ℕ) :
    Real.log (2 * halfCutoff N) ≤ logScale (N + 1) := by
  have hx := halfCutoff_pos N
  have hxT := halfCutoff_le_succ N
  have hlog := Real.log_le_log hx hxT
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne']
  dsimp [logScale]
  linarith

/-- Uniform absolute bound for the full arithmetic Perron error series. -/
theorem exists_uniform_half_error :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (N : ℕ),
      (∀ n : ℕ, ‖f n‖ ≤ Λ n) →
      (∑' n : ℕ, errorWeight f (halfCutoff N)
        (1 + (logScale (N + 1))⁻¹) n) ≤
        K * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 2 := by
  obtain ⟨C, hC, hζ⟩ := exists_mangoldt_dirichlet_bound
  let K : ℝ := (Real.log 2)⁻¹ * Real.exp 1 * C + 48
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro f N hf
  let x := halfCutoff N
  let T : ℝ := (N + 1 : ℕ)
  let L := logScale (N + 1)
  have hx : 0 < x := halfCutoff_pos N
  have hT : 1 ≤ T := by dsimp [T]; push_cast; have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hL : 1 ≤ L := logScale_ge_one (N + 1)
  have hLp : 0 < L := by linarith
  have ha : 0 < L⁻¹ := inv_pos.mpr hLp
  have ha1 : L⁻¹ ≤ 1 := by exact (inv_le_one₀ hLp).2 hL
  have hbase := tsum_errorWeight_le f N L⁻¹ C ha ha1 hC hζ hf
  have hpow : x ^ (1 + L⁻¹) ≤ Real.exp 1 * T := halfCutoff_rpow_le N
  have hlog : Real.log (2 * x) ≤ L := log_twice_halfCutoff_le N
  have hharm : (harmonic (N + 1) : ℝ) ≤ L := harmonic_le_one_add_log (N + 1)
  have hharm0 : 0 ≤ (harmonic (N + 1) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    apply Finset.sum_nonneg
    intro n hn
    simp only [Rat.cast_inv, Rat.cast_natCast]
    positivity
  have hxT : x ≤ T := halfCutoff_le_succ N
  have hlog0 : 0 ≤ Real.log (2 * x) := by
    apply Real.log_nonneg
    dsimp [x, halfCutoff]
    have := Nat.cast_nonneg (α := ℝ) N
    linarith
  have hinv : C / (L⁻¹) ^ 2 = C * L ^ 2 := by field_simp
  rw [hinv] at hbase
  have hp0 : 0 ≤ C * L ^ 2 := by positivity
  have hfar : (Real.log 2)⁻¹ * (x ^ (1 + L⁻¹) * (C * L ^ 2)) ≤
      (Real.log 2)⁻¹ * ((Real.exp 1 * T) * (C * L ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hp0) (inv_nonneg.mpr hlog2.le)
  have hnear : 48 * x * Real.log (2 * x) * (harmonic (N + 1) : ℝ) ≤
      48 * T * L * L := by
    gcongr
  calc
    _ ≤ (Real.log 2)⁻¹ * (x ^ (1 + L⁻¹) * (C * L ^ 2)) +
        48 * x * Real.log (2 * x) * (harmonic (N + 1) : ℝ) := hbase
    _ ≤ (Real.log 2)⁻¹ * ((Real.exp 1 * T) * (C * L ^ 2)) + 48 * T * L * L :=
      add_le_add hfar hnear
    _ = _ := by dsimp [K]; ring

#print axioms halfCutoff_rpow_le
#print axioms log_twice_halfCutoff_le
#print axioms exists_uniform_half_error
end GPY.PerronUniform

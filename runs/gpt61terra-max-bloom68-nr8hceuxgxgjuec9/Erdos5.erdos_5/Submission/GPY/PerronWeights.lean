import Submission.GPY.PerronHalf

/-!
# Uniform near- and far-frequency bounds for Perron truncation

For a half-integer cutoff, the arithmetic Perron error is split into a far
Dirichlet-series tail and a short harmonic sum around the cutoff.  These
estimates are uniform for any coefficients dominated by von Mangoldt and
are independent of character zero-free regions.
-/

open Complex Real Set Filter MeasureTheory Finset
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 10000000
namespace GPY.PerronWeights
open GPY.PerronHalf GPY.PerronError GPY.PerronZetaBound

/-- Absolute Dirichlet mass, multiplied by the cutoff scale. -/
noncomputable def baseWeight (f : ℕ → ℂ) (x c : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ‖f n‖ * (x / (n : ℝ)) ^ c

theorem baseWeight_nonneg (f : ℕ → ℂ) (x c : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ baseWeight f x c n := by
  unfold baseWeight
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (div_nonneg hx (Nat.cast_nonneg _)) _)

/-- The finite reciprocal-distance weight near the half-integer cutoff. -/
noncomputable def nearWeight (N n : ℕ) : ℝ :=
  if n ∈ Finset.Icc 1 (2 * N + 1) then |halfCutoff N - (n : ℝ)|⁻¹ else 0

theorem nearWeight_nonneg (N n : ℕ) : 0 ≤ nearWeight N n := by
  unfold nearWeight
  split_ifs
  · exact inv_nonneg.mpr (abs_nonneg _)
  · exact le_rfl

theorem summable_nearWeight (N : ℕ) : Summable (nearWeight N) := by
  apply summable_of_ne_finset_zero (s := Finset.Icc 1 (2 * N + 1))
  intro n hn
  simp [nearWeight, hn]

theorem tsum_nearWeight_le (N : ℕ) :
    (∑' n : ℕ, nearWeight N n) ≤ 4 * (harmonic (N + 1) : ℝ) := by
  rw [tsum_eq_sum (s := Finset.Icc 1 (2 * N + 1))]
  · calc
      _ = ∑ n ∈ Finset.Icc 1 (2 * N + 1), |halfCutoff N - (n : ℝ)|⁻¹ := by
        apply Finset.sum_congr rfl
        intro n hn
        simp only [nearWeight, if_pos hn]
      _ ≤ _ := sum_halfCutoff_inv_distance_le N
  · intro n hn
    simp [nearWeight, hn]

/-- Away from the interval `[x/2,2x]`, the logarithmic denominator is at
least `log 2`. -/
theorem log_two_le_abs_log_of_far (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 0 < n)
    (hfar : (n : ℝ) < x / 2 ∨ 2 * x < (n : ℝ)) :
    Real.log 2 ≤ |Real.log (x / (n : ℝ))| := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rcases hfar with hsmall | hlarge
  · have hz : (2 : ℝ) ≤ x / (n : ℝ) := (le_div_iff₀ hnr).2 (by linarith)
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hz
    exact hlog.trans (le_abs_self _)
  · exact log_two_le_abs_log_div x hx n hlarge.le

/-- The total absolute base weight is dominated by the von Mangoldt
Dirichlet mass. -/
theorem summable_baseWeight (f : ℕ → ℂ) (x c : ℝ) (hx : 0 < x) (hc : 1 < c)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ Λ n) : Summable (baseWeight f x c) := by
  have hmajor := (summable_mangoldt_real c hc).mul_left (x ^ c)
  apply hmajor.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (baseWeight_nonneg f x c hx.le n)]
  by_cases hn : n = 0
  · simp [baseWeight, hn]
  · have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [baseWeight, if_neg hn, Real.div_rpow hx.le hnr.le]
    have hcoef := hf n
    have hp := Real.rpow_nonneg (Nat.cast_nonneg n) c
    calc
      _ ≤ Λ n * (x ^ c / (n : ℝ) ^ c) :=
        mul_le_mul_of_nonneg_right hcoef (div_nonneg (Real.rpow_nonneg hx.le c) hp)
      _ = x ^ c * (Λ n / (n : ℝ) ^ c) := by ring

theorem tsum_baseWeight_le (f : ℕ → ℂ) (x a C : ℝ) (hx : 0 < x)
    (ha : 0 < a) (ha1 : a ≤ 1) (hC : 0 < C)
    (hζ : ∀ b : ℝ, 0 < b → b ≤ 1 →
      (∑' n : ℕ, Λ n / (n : ℝ) ^ (1 + b)) ≤ C / b ^ 2)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ Λ n) :
    (∑' n : ℕ, baseWeight f x (1 + a) n) ≤ x ^ (1 + a) * (C / a ^ 2) := by
  have hbase := summable_baseWeight f x (1 + a) hx (by linarith) hf
  have hmajor := (summable_mangoldt_real (1 + a) (by linarith)).mul_left (x ^ (1 + a))
  have hpoint (n : ℕ) : baseWeight f x (1 + a) n ≤
      x ^ (1 + a) * (Λ n / (n : ℝ) ^ (1 + a)) := by
    by_cases hn : n = 0
    · simp [baseWeight, hn]
    · have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [baseWeight, if_neg hn, Real.div_rpow hx.le hnr.le]
      have hcoef := hf n
      calc
        _ ≤ Λ n * (x ^ (1 + a) / (n : ℝ) ^ (1 + a)) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = _ := by ring
  have hsum := Summable.tsum_le_tsum hpoint hbase hmajor
  rw [tsum_mul_left] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left (hζ a ha ha1) (Real.rpow_nonneg hx.le _))

/-- On the near interval, each error term is bounded by a reciprocal
half-integer distance. -/
theorem errorWeight_near_le (f : ℕ → ℂ) (N n : ℕ) (c : ℝ)
    (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (hn : 0 < n)
    (hnear₁ : halfCutoff N / 2 ≤ (n : ℝ))
    (hnear₂ : (n : ℝ) ≤ 2 * halfCutoff N)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ Λ n) :
    errorWeight f (halfCutoff N) c n ≤
      12 * halfCutoff N * Real.log (2 * halfCutoff N) *
        |halfCutoff N - (n : ℝ)|⁻¹ := by
  let x := halfCutoff N
  let y : ℝ := n
  have hx : 0 < x := halfCutoff_pos N
  have hy : 0 < y := by dsimp [y]; exact_mod_cast hn
  have hy1 : 1 ≤ y := by dsimp [y]; exact_mod_cast hn
  have hz0 : 0 ≤ x / y := div_nonneg hx.le hy.le
  have hz2 : x / y ≤ 2 := (div_le_iff₀ hy).2 (by linarith)
  have hp1 : (x / y) ^ c ≤ (2 : ℝ) ^ c := Real.rpow_le_rpow hz0 hz2 hc0
  have hp2 : (2 : ℝ) ^ c ≤ 4 := by
    calc
      _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
      _ = 4 := by norm_num [Real.rpow_natCast]
  have hpow : (x / y) ^ c ≤ 4 := hp1.trans hp2
  have hlog : ‖f n‖ ≤ Real.log (2 * x) := by
    exact (hf n).trans (ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hy hnear₂))
  have hlog0 : 0 ≤ Real.log (2 * x) := (norm_nonneg (f n)).trans hlog
  have hinv := inv_abs_log_halfCutoff_le N n hn hnear₂
  have hinv0 : 0 ≤ 3 * x * |x - y|⁻¹ := by positivity
  rw [errorWeight, if_neg (by omega : n ≠ 0)]
  change ‖f n‖ * (x / y) ^ c / |Real.log (x / y)| ≤
    12 * x * Real.log (2 * x) * |x - y|⁻¹
  calc
    _ = (‖f n‖ * (x / y) ^ c) * |Real.log (x / y)|⁻¹ := by ring
    _ ≤ (Real.log (2 * x) * 4) * (3 * x * |x - y|⁻¹) := by
      apply mul_le_mul
      · exact mul_le_mul hlog hpow (Real.rpow_nonneg hz0 c) hlog0
      · exact hinv
      · exact inv_nonneg.mpr (abs_nonneg _)
      · exact mul_nonneg hlog0 (by norm_num)
    _ = _ := by ring

/-- Pointwise near/far decomposition of the explicit Perron error weight. -/
theorem errorWeight_le_base_add_near (f : ℕ → ℂ) (N n : ℕ) (c : ℝ)
    (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (hf : ∀ n : ℕ, ‖f n‖ ≤ Λ n) :
    errorWeight f (halfCutoff N) c n ≤
      (Real.log 2)⁻¹ * baseWeight f (halfCutoff N) c n +
        (12 * halfCutoff N * Real.log (2 * halfCutoff N)) * nearWeight N n := by
  let x := halfCutoff N
  have hx : 0 < x := halfCutoff_pos N
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbase0 : 0 ≤ (Real.log 2)⁻¹ * baseWeight f x c n := by
    exact mul_nonneg (inv_nonneg.mpr hlog2.le) (baseWeight_nonneg f x c hx.le n)
  have h2x1 : 1 ≤ 2 * x := by dsimp [x, halfCutoff]; have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hlog0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg h2x1
  have hnear0 : 0 ≤ (12 * x * Real.log (2 * x)) * nearWeight N n := by
    exact mul_nonneg (by positivity) (nearWeight_nonneg N n)
  by_cases hn : n = 0
  · subst n
    simp [errorWeight, baseWeight, nearWeight]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    by_cases hnear : x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x
    · have hmem : n ∈ Finset.Icc 1 (2 * N + 1) := by
        apply Finset.mem_Icc.mpr
        constructor
        · omega
        · have hbound : (n : ℝ) ≤ (2 * N + 1 : ℕ) := by
            have ht := hnear.2
            dsimp [x, halfCutoff] at ht
            push_cast
            linarith
          exact_mod_cast hbound
      have hb := errorWeight_near_le f N n c hc0 hc2 hnpos hnear.1 hnear.2 hf
      have hnw : nearWeight N n = |x - (n : ℝ)|⁻¹ := by simp [nearWeight, hmem, x]
      rw [hnw]
      linarith
    · have hfar : (n : ℝ) < x / 2 ∨ 2 * x < (n : ℝ) := by
        by_cases hsmall : (n : ℝ) < x / 2
        · exact Or.inl hsmall
        · exact Or.inr (lt_of_not_ge (fun h => hnear ⟨le_of_not_gt hsmall, h⟩))
      have hlog := log_two_le_abs_log_of_far x hx n hnpos hfar
      have hinv := inv_anti₀ hlog2 hlog
      have hb := baseWeight_nonneg f x c hx.le n
      have herr : errorWeight f x c n ≤ (Real.log 2)⁻¹ * baseWeight f x c n := by
        rw [errorWeight, baseWeight, if_neg hn, if_neg hn]
        calc
          _ = (‖f n‖ * (x / (n : ℝ)) ^ c) * |Real.log (x / (n : ℝ))|⁻¹ := by ring
          _ ≤ (‖f n‖ * (x / (n : ℝ)) ^ c) * (Real.log 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = _ := by ring
      linarith

/-- Uniform estimate for the full Perron error series: a zeta-pole term
plus a local harmonic term. -/
theorem tsum_errorWeight_le (f : ℕ → ℂ) (N : ℕ) (a C : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hC : 0 < C)
    (hζ : ∀ b : ℝ, 0 < b → b ≤ 1 →
      (∑' n : ℕ, Λ n / (n : ℝ) ^ (1 + b)) ≤ C / b ^ 2)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ Λ n) :
    (∑' n : ℕ, errorWeight f (halfCutoff N) (1 + a) n) ≤
      (Real.log 2)⁻¹ * (halfCutoff N ^ (1 + a) * (C / a ^ 2)) +
        48 * halfCutoff N * Real.log (2 * halfCutoff N) * (harmonic (N + 1) : ℝ) := by
  let x := halfCutoff N
  have hx : 0 < x := halfCutoff_pos N
  have hcoef : 0 ≤ 12 * x * Real.log (2 * x) := by
    have h2x1 : 1 ≤ 2 * x := by dsimp [x, halfCutoff]; have := Nat.cast_nonneg (α := ℝ) N; linarith
    have := Real.log_nonneg h2x1
    positivity
  have hfconv : LSeriesSummable f ((1 + a : ℝ) : ℂ) := by
    have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt
      (s := ((1 + a : ℝ) : ℂ)) (by simp; linarith)
    rw [LSeriesSummable, ← summable_norm_iff] at hΛ ⊢
    apply hΛ.of_nonneg_of_le (fun n => norm_nonneg _) 
    intro n
    apply LSeries.norm_term_le
    simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] using hf n
  have herr := summable_errorWeight f x (1 + a) hx hfconv
  have hbase := summable_baseWeight f x (1 + a) hx (by linarith) hf
  have hnear := summable_nearWeight N
  have hupper := (hbase.mul_left (Real.log 2)⁻¹).add (hnear.mul_left (12 * x * Real.log (2 * x)))
  have hpoint (n : ℕ) := errorWeight_le_base_add_near f N n (1 + a) (by linarith) (by linarith) hf
  have hsum := Summable.tsum_le_tsum hpoint herr hupper
  rw [Summable.tsum_add (hbase.mul_left _) (hnear.mul_left _), tsum_mul_left, tsum_mul_left] at hsum
  have hb := tsum_baseWeight_le f x a C hx ha ha1 hC hζ hf
  have hn := tsum_nearWeight_le N
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
  calc
    _ ≤ (Real.log 2)⁻¹ * (∑' n, baseWeight f x (1 + a) n) +
        (12 * x * Real.log (2 * x)) * (∑' n, nearWeight N n) := hsum
    _ ≤ (Real.log 2)⁻¹ * (x ^ (1 + a) * (C / a ^ 2)) +
        (12 * x * Real.log (2 * x)) * (4 * (harmonic (N + 1) : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hb hlog2) (mul_le_mul_of_nonneg_left hn hcoef)
    _ = _ := by ring

#print axioms summable_nearWeight
#print axioms tsum_nearWeight_le
#print axioms summable_baseWeight
#print axioms tsum_baseWeight_le
#print axioms errorWeight_near_le
#print axioms errorWeight_le_base_add_near
#print axioms tsum_errorWeight_le
end GPY.PerronWeights

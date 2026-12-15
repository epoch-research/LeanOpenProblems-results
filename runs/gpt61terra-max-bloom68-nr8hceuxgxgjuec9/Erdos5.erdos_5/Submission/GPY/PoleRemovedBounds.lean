import Submission.GPY.UniformNearOrigin

/-!
# Quantitative local bounds for the pole-removed zeta function

The entire pole-removed zeta factor is locally Lipschitz at its value `1`.
A separate elementary algebra estimate controls ratios and their powers near
`1`, without invoking a zero-free region.  These estimates are useful on
bounded scaled-frequency boxes in the GPY Mellin integrals.
-/

open Complex Real Finset Filter Asymptotics
open scoped Topology BigOperators
set_option maxHeartbeats 5000000
namespace GPY.PoleRemovedBounds
open GPY.ScaledEulerPointwise

/-- Local first-order control of the entire factor obtained after removing
the pole of zeta. -/
theorem poleRemoved_local_linear :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      ‖poleRemoved z - 1‖ ≤ C * ‖z‖ := by
  have hd : DifferentiableAt ℂ poleRemoved 0 := by
    unfold poleRemoved
    exact (differentiable_riemannZeta₁.differentiableAt).comp 0 (by fun_prop)
  obtain ⟨C, hC, hbig⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hbig.bound
  refine ⟨C, r, hC, hr, ?_⟩
  intro z hz
  have h := hball (y := z) (by simpa only [dist_zero_right] using hz)
  simpa only [poleRemoved_zero, sub_zero] using h

/-- A complex number within distance `u ≤ 1/2` of `1` has norm in
`[1/2,3/2]`. -/
theorem norm_bounds_near_one (z : ℂ) (u : ℝ) (hu : u ≤ 1 / 2)
    (hz : ‖z - 1‖ ≤ u) : 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2 := by
  have hlow := norm_sub_norm_le (1 : ℂ) z
  have hup := norm_sub_norm_le z (1 : ℂ)
  simp only [norm_one, norm_sub_rev (1 : ℂ) z] at hlow
  simp only [norm_one] at hup
  constructor <;> linarith

/-- The quotient `a/(bc)` is linearly close to `1` when all three inputs
are close to `1`. -/
theorem norm_ratio_sub_one_le (a b c : ℂ) (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    (ha : ‖a - 1‖ ≤ u) (hb : ‖b - 1‖ ≤ u) (hc : ‖c - 1‖ ≤ u) :
    ‖a / (b * c) - 1‖ ≤ 16 * u := by
  obtain ⟨hblo, hbhi⟩ := norm_bounds_near_one b u hu hb
  obtain ⟨hclo, hchi⟩ := norm_bounds_near_one c u hu hc
  have hb0 : b ≠ 0 := by intro h; rw [h, norm_zero] at hblo; linarith
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hclo; linarith
  have hden : (1 / 4 : ℝ) ≤ ‖b * c‖ := by rw [norm_mul]; nlinarith
  have hnum : ‖a - b * c‖ ≤ 4 * u := by
    have heq : a - b * c = (a - 1) - (b - 1) - b * (c - 1) := by ring
    rw [heq]
    have htri := norm_sub_le ((a - 1) - (b - 1)) (b * (c - 1))
    have htri' := norm_sub_le (a - 1) (b - 1)
    have hmul : ‖b * (c - 1)‖ ≤ (3 / 2 : ℝ) * u := by
      rw [norm_mul]
      exact mul_le_mul hbhi hc (norm_nonneg _) (by norm_num)
    nlinarith
  have heq : a / (b * c) - 1 = (a - b * c) / (b * c) := by
    field_simp
  rw [heq, norm_div]
  have hbound := div_le_div₀ (show 0 ≤ 4 * u by positivity) hnum
    (show (0 : ℝ) < 1 / 4 by norm_num) hden
  calc
    _ ≤ (4 * u) / (1 / 4 : ℝ) := hbound
    _ = 16 * u := by ring

/-- A geometric-sum bound for powers near one; no inverse is used. -/
theorem norm_pow_sub_one_le (q : ℂ) (hq : ‖q‖ ≤ 9) (d : ℕ) :
    ‖q ^ d - 1‖ ≤ (d : ℝ) * (9 : ℝ) ^ d * ‖q - 1‖ := by
  have hsum : ‖∑ i ∈ Finset.range d, q ^ i‖ ≤ (d : ℝ) * (9 : ℝ) ^ d := by
    calc
      _ ≤ ∑ i ∈ Finset.range d, ‖q ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range d, (9 : ℝ) ^ d := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) hq i).trans
          (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt (Finset.mem_range.mp hi)))
      _ = _ := by simp
  rw [← geom_sum_mul q d, norm_mul]
  exact mul_le_mul_of_nonneg_right hsum (norm_nonneg _)

/-- Uniform in all degrees up to `k`, the ratio of near-one factors has a
linear error. -/
theorem norm_ratio_pow_sub_one_le (k d : ℕ) (hd : d ≤ k)
    (a b c : ℂ) (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    (ha : ‖a - 1‖ ≤ u) (hb : ‖b - 1‖ ≤ u) (hc : ‖c - 1‖ ≤ u) :
    ‖(a / (b * c)) ^ d - 1‖ ≤ (16 * (k : ℝ) * (9 : ℝ) ^ k) * u := by
  let q := a / (b * c)
  have hq1 : ‖q - 1‖ ≤ 16 * u := norm_ratio_sub_one_le a b c u hu0 hu ha hb hc
  have hq : ‖q‖ ≤ 9 := by
    have h := norm_sub_norm_le q (1 : ℂ)
    simp only [norm_one] at h
    nlinarith
  have hdR : (d : ℝ) ≤ k := by exact_mod_cast hd
  have hpow : (9 : ℝ) ^ d ≤ (9 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hd
  have hcoeff : (d : ℝ) * (9 : ℝ) ^ d ≤ (k : ℝ) * (9 : ℝ) ^ k :=
    mul_le_mul hdR hpow (by positivity) (Nat.cast_nonneg _)
  have hstep := norm_pow_sub_one_le q hq d
  have hbound : (d : ℝ) * (9 : ℝ) ^ d * ‖q - 1‖ ≤
      ((k : ℝ) * (9 : ℝ) ^ k) * (16 * u) :=
    mul_le_mul hcoeff hq1 (norm_nonneg _) (by positivity)
  calc
    _ ≤ (d : ℝ) * (9 : ℝ) ^ d * ‖q - 1‖ := hstep
    _ ≤ ((k : ℝ) * (9 : ℝ) ^ k) * (16 * u) := hbound
    _ = _ := by ring

#print axioms poleRemoved_local_linear
#print axioms norm_bounds_near_one
#print axioms norm_ratio_sub_one_le
#print axioms norm_pow_sub_one_le
#print axioms norm_ratio_pow_sub_one_le
end GPY.PoleRemovedBounds

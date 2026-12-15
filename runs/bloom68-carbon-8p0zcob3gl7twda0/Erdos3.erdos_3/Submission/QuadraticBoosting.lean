import Submission.BinaryCubeAP

/-!
# Transcendental-Free Quadratic-Spline Boosting & Dense-Model Container Engine

Replacing exponential multiplicative weights with the quadratic-linear spline potential
`quadPot B w` (whose derivative is the `[0, B]`-clamped identity `quadGrad B w = min B (max 0 w)`)
yields a 100% rational, calculus-free Dense-Model / Boosting engine:

1. **`quadPot_step_le`**: Exact second-order smoothness inequality
   `quadPot B (w + δ) ≤ quadPot B w + quadGrad B w * δ + δ ^ 2 / 2` for all `w, δ ∈ ℝ`.
2. **`quadLagrangian_step_ge`**: Any bounded test function `ψ : ι → [-1, 1]` correlating with
   `μ - quadGrad B ∘ w` by `η` increases the dual Lagrangian by at least `(η ^ 2 / 2) * ∑ x, W x`.
3. **`mul_sub_quadPot_le` & `exists_ramp_container_of_lagrangian_gt`**: Pointwise bound
   `y * w - quadPot B w ≤ B * y + (y - B) * max 0 (w - B)` (`y ≥ 0`), which combines directly with
   `exists_unitRamp_density_increment` (`Submission.BinaryCubeAP`) to extract a single `[0, 1]`-valued
   1-Lipschitz ramp container of density `> B` whenever the Lagrangian exceeds `B * ∑ x, W x * μ x`.
-/

namespace Erdos3

section QuadraticSpline

/-- Capped quadratic-linear convex potential with slope clamped to `[0, B]`. -/
noncomputable def quadPot (B w : ℝ) : ℝ :=
  if w ≤ 0 then 0 else if w ≤ B then w ^ 2 / 2 else B * w - B ^ 2 / 2

/-- Clamped derivative `min B (max 0 w) ∈ [0, B]` of `quadPot B`. -/
def quadGrad (B w : ℝ) : ℝ :=
  min B (max 0 w)

theorem quadGrad_nonneg {B : ℝ} (hB : 0 ≤ B) (w : ℝ) : 0 ≤ quadGrad B w :=
  le_min hB (le_max_left 0 w)

theorem quadGrad_le {B : ℝ} (w : ℝ) : quadGrad B w ≤ B :=
  min_le_left B _

/-- **Exact Quadratic-Spline Smoothness Inequality**:
For every `B ≥ 0` and all `w, δ ∈ ℝ`,
`quadPot B (w + δ) ≤ quadPot B w + quadGrad B w * δ + δ ^ 2 / 2`. -/
theorem quadPot_step_le {B : ℝ} (hB : 0 ≤ B) (w δ : ℝ) :
    quadPot B (w + δ) ≤ quadPot B w + quadGrad B w * δ + δ ^ 2 / 2 := by
  unfold quadPot quadGrad
  by_cases hw0 : w ≤ 0
  · have hgrad : min B (max 0 w) = 0 := by
      rw [max_eq_left hw0, min_eq_right hB]
    rw [if_pos hw0, hgrad]
    by_cases hwd0 : w + δ ≤ 0
    · rw [if_pos hwd0]; nlinarith [sq_nonneg δ]
    · rw [if_neg hwd0]
      by_cases hwdB : w + δ ≤ B
      · rw [if_pos hwdB]; nlinarith
      · rw [if_neg hwdB]; nlinarith [sq_nonneg (w + δ - B)]
  · rw [if_neg hw0]
    have hw_pos : 0 ≤ w := le_of_not_ge hw0
    by_cases hwB : w ≤ B
    · have hgrad : min B (max 0 w) = w := by
        rw [max_eq_right hw_pos, min_eq_right hwB]
      rw [if_pos hwB, hgrad]
      by_cases hwd0 : w + δ ≤ 0
      · rw [if_pos hwd0]; nlinarith [sq_nonneg (w + δ)]
      · rw [if_neg hwd0]
        by_cases hwdB : w + δ ≤ B
        · rw [if_pos hwdB]; nlinarith
        · rw [if_neg hwdB]; nlinarith [sq_nonneg (w + δ - B)]
    · have hw_gtB : B ≤ w := le_of_not_ge hwB
      have hgrad : min B (max 0 w) = B := by
        rw [max_eq_right hw_pos, min_eq_left hw_gtB]
      rw [if_neg hwB, hgrad]
      by_cases hwd0 : w + δ ≤ 0
      · rw [if_pos hwd0]; nlinarith [sq_nonneg (B + δ)]
      · rw [if_neg hwd0]
        by_cases hwdB : w + δ ≤ B
        · rw [if_pos hwdB]; nlinarith
        · rw [if_neg hwdB]; nlinarith [sq_nonneg δ]

/-- **Pointwise Dual Fenchel Cap**:
For every `B ≥ 0`, `y ≥ 0`, and `w ∈ ℝ`,
`y * w - quadPot B w ≤ B * y + (y - B) * max 0 (w - B)`. -/
theorem mul_sub_quadPot_le {B y : ℝ} (hB : 0 ≤ B) (hy : 0 ≤ y) (w : ℝ) :
    y * w - quadPot B w ≤ B * y + (y - B) * max 0 (w - B) := by
  unfold quadPot
  by_cases hw0 : w ≤ 0
  · rw [if_pos hw0, max_eq_left (by linarith)]
    nlinarith
  · rw [if_neg hw0]
    by_cases hwB : w ≤ B
    · rw [if_pos hwB, max_eq_left (by linarith)]
      nlinarith [sq_nonneg w]
    · rw [if_neg hwB, max_eq_right (by linarith)]
      nlinarith [sq_nonneg B]

/-- Weighted dual Lagrangian `∑ x ∈ s, W x * (μ x * w x - quadPot B (w x))`. -/
noncomputable def quadLagrangian {ι : Type*} (s : Finset ι)
    (B : ℝ) (W μ w : ι → ℝ) : ℝ :=
  ∑ x ∈ s, W x * (μ x * w x - quadPot B (w x))

/-- **Single-Step Boosting Potential Increment**:
If `0 ≤ W`, `|ψ x| ≤ 1` on `s`, and `∑ x ∈ s, W x * (μ x - quadGrad B (w x)) * ψ x ≥ η * ∑ x ∈ s, W x`
with `0 ≤ η`, then updating `w' x = w x + η * ψ x` increases `quadLagrangian` by at least
`(η ^ 2 / 2) * ∑ x ∈ s, W x`. -/
theorem quadLagrangian_step_ge {ι : Type*} (s : Finset ι)
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (W μ w ψ : ι → ℝ)
    (hW : ∀ x ∈ s, 0 ≤ W x)
    (hψ : ∀ x ∈ s, |ψ x| ≤ 1)
    (hcorr : η * (∑ x ∈ s, W x) ≤ ∑ x ∈ s, W x * (μ x - quadGrad B (w x)) * ψ x) :
    quadLagrangian s B W μ w + (η ^ 2 / 2) * (∑ x ∈ s, W x) ≤
      quadLagrangian s B W μ (fun x ↦ w x + η * ψ x) := by
  unfold quadLagrangian
  have hpt : ∀ x ∈ s,
      W x * (μ x * w x - quadPot B (w x)) +
          η * (W x * (μ x - quadGrad B (w x)) * ψ x) - (η ^ 2 / 2) * W x ≤
        W x * (μ x * (w x + η * ψ x) - quadPot B (w x + η * ψ x)) := by
    intro x hx
    have hstep := quadPot_step_le hB (w x) (η * ψ x)
    have hψ_sq : (ψ x) ^ 2 ≤ 1 := by
      have habs := hψ x hx
      rw [abs_le] at habs
      nlinarith
    have hδ_sq : (η * ψ x) ^ 2 ≤ η ^ 2 := by
      rw [mul_pow]
      nlinarith [sq_nonneg η]
    have hW_nn := hW x hx
    have hw_step := mul_le_mul_of_nonneg_left hstep hW_nn
    have hw_δ := mul_le_mul_of_nonneg_left hδ_sq hW_nn
    nlinarith
  have hsum := Finset.sum_le_sum hpt
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hη_corr := mul_le_mul_of_nonneg_left hcorr hη
  nlinarith

/-- **High-Lagrangian to 1-Lipschitz Ramp Container Theorem**:
Whenever `quadLagrangian s B W μ w > B * ∑ x ∈ s, W x * μ x` and `max 0 (w x - B) ≤ K` on `s`,
there exists an integer threshold `m < K` such that the `[0, 1]`-valued 1-Lipschitz ramp
`x ↦ unitRamp m (max 0 (w x - B))` achieves relative density strictly exceeding `B`:
`B * ∑ x ∈ s, W x * unitRamp m (max 0 (w x - B)) < ∑ x ∈ s, (W x * μ x) * unitRamp m (max 0 (w x - B))`. -/
theorem exists_ramp_container_of_lagrangian_gt {ι : Type*} (s : Finset ι)
    {B : ℝ} (hB : 0 ≤ B) {K : ℕ}
    (W μ w : ι → ℝ)
    (hW : ∀ x ∈ s, 0 ≤ W x) (hμ : ∀ x ∈ s, 0 ≤ μ x)
    (hwK : ∀ x ∈ s, max 0 (w x - B) ≤ (K : ℝ))
    (hlag : B * (∑ x ∈ s, W x * μ x) < quadLagrangian s B W μ w) :
    ∃ m < K,
      B * (∑ x ∈ s, W x * unitRamp m (max 0 (w x - B))) <
        ∑ x ∈ s, (W x * μ x) * unitRamp m (max 0 (w x - B)) := by
  have hupper :
      quadLagrangian s B W μ w ≤
        B * (∑ x ∈ s, W x * μ x) +
          ∑ x ∈ s, (W x * μ x - B * W x) * max 0 (w x - B) := by
    unfold quadLagrangian
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hcap := mul_le_mul_of_nonneg_left
      (mul_sub_quadPot_le hB (hμ x hx) (w x)) (hW x hx)
    linarith
  have hpos : 0 < ∑ x ∈ s, (W x * μ x - B * W x) * max 0 (w x - B) := by linarith
  by_contra hnone
  simp only [not_exists, not_and, not_lt] at hnone
  have hsum_le :
      ∑ m ∈ Finset.range K,
          (∑ x ∈ s, (W x * μ x) * unitRamp m (max 0 (w x - B))) ≤
        ∑ m ∈ Finset.range K,
          B * (∑ x ∈ s, W x * unitRamp m (max 0 (w x - B))) :=
    Finset.sum_le_sum fun m hm ↦ hnone m (Finset.mem_range.mp hm)
  have hlhs :
      ∑ m ∈ Finset.range K,
          (∑ x ∈ s, (W x * μ x) * unitRamp m (max 0 (w x - B))) =
        ∑ x ∈ s, (W x * μ x) * max 0 (w x - B) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← Finset.mul_sum, sum_unitRamp_eq K (le_max_left 0 _) (hwK x hx)]
  have hrhs :
      ∑ m ∈ Finset.range K,
          B * (∑ x ∈ s, W x * unitRamp m (max 0 (w x - B))) =
        B * ∑ x ∈ s, W x * max 0 (w x - B) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← Finset.mul_sum, sum_unitRamp_eq K (le_max_left 0 _) (hwK x hx)]
  rw [hlhs, hrhs] at hsum_le
  have hsplit :
      ∑ x ∈ s, (W x * μ x - B * W x) * max 0 (w x - B) =
        (∑ x ∈ s, (W x * μ x) * max 0 (w x - B)) -
          B * ∑ x ∈ s, W x * max 0 (w x - B) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  linarith

/-- **Automatic High-Density Termination Lemma**:
Whenever `μ x ≤ B` pointwise on `s` (i.e. normalized subset density satisfies `α ≥ 1 / B`),
`quadLagrangian s B W μ w ≤ B * ∑ x ∈ s, W x * μ x` holds unconditionally for **every** dual
weight `w : ι → ℝ`, forcing any `η`-boosting loop from `w₀ = 0` (`quadLagrangian = 0`) to
terminate in at most `⌊2 * B / η ^ 2⌋` steps when `∑ W * μ = ∑ W > 0`. -/
theorem quadLagrangian_le_of_pointwise_le {ι : Type*} (s : Finset ι)
    {B : ℝ} (hB : 0 ≤ B) (W μ w : ι → ℝ)
    (hW : ∀ x ∈ s, 0 ≤ W x) (hμ_nn : ∀ x ∈ s, 0 ≤ μ x)
    (hμ_le : ∀ x ∈ s, μ x ≤ B) :
    quadLagrangian s B W μ w ≤ B * ∑ x ∈ s, W x * μ x := by
  unfold quadLagrangian
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have hcap := mul_le_mul_of_nonneg_left
    (mul_sub_quadPot_le hB (hμ_nn x hx) (w x)) (hW x hx)
  have hnonpos : (μ x - B) * max 0 (w x - B) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [hμ_le x hx]) (le_max_left 0 _)
  have hw_nonpos := mul_le_mul_of_nonneg_left hnonpos (hW x hx)
  linarith

end QuadraticSpline

end Erdos3

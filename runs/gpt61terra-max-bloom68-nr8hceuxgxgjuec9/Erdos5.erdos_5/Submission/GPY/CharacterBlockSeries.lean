import Submission.GPY.CharacterBlocks
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex

/-!
# Holomorphic character block series

Grouping a nonprincipal character's Dirichlet series into complete periods
produces a locally uniformly convergent holomorphic series on `Re s > 0`.
The finite regrouping identity is exact.  This construction avoids treating a
conditionally convergent ordinary Dirichlet series as an unordered `tsum`.
-/

open Complex Real Set Filter Finset
open scoped Topology BigOperators
set_option maxHeartbeats 10000000
namespace GPY.CharacterBlockSeries
open GPY.CharacterBlocks

/-- Infinite sum of complete character blocks after a finite cutoff. -/
noncomputable def characterBlockSeries (q M : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑' k : ℕ, characterBlock q M k χ s

/-- Each finite character block is an entire function of the exponent. -/
theorem differentiable_characterBlock (q M k : ℕ) (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (characterBlock q M k χ) := by
  unfold characterBlock
  apply Differentiable.fun_sum
  intro j hj
  have hn : (((M + k * q + 1 + j : ℕ)) : ℂ) ≠ 0 := by
    exact_mod_cast (show M + k * q + 1 + j ≠ 0 by omega)
  exact (differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl hn))

/-- A simple uniform majorant independent of the block cutoff. -/
theorem norm_characterBlock_le_simple {q : ℕ} [NeZero q] (M k : ℕ)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    ‖characterBlock q M k χ s‖ ≤
      (q : ℝ) ^ 2 * ‖s‖ * (((k + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have ha : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hab : ((k + 1 : ℕ) : ℝ) ≤ ((M + k * q + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show k + 1 ≤ M + k * q + 1 by nlinarith)
  have hp := Real.rpow_le_rpow_of_nonpos ha hab (show -s.re - 1 ≤ 0 by linarith)
  exact (norm_characterBlock_le M k χ hχ s hs).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))

/-- Absolute convergence of the complete-block series for `Re s > 0`. -/
theorem summable_characterBlock {q : ℕ} [NeZero q] (M : ℕ)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    Summable (fun k : ℕ => characterBlock q M k χ s) := by
  have hp : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ (-s.re - 1))) :=
    (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) ^ (-s.re - 1)) 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith))
  exact (hp.mul_left ((q : ℝ) ^ 2 * ‖s‖)).of_norm_bounded
    (fun k => norm_characterBlock_le_simple M k χ hχ s hs)

/-- The complete-block series is holomorphic on `Re s > 0`. -/
theorem differentiableOn_characterBlockSeries {q : ℕ} [NeZero q] (M : ℕ)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (characterBlockSeries q M χ) {s : ℂ | 0 < s.re} := by
  intro z hz
  change 0 < z.re at hz
  let r : ℝ := z.re / 2
  let C : ℝ := (q : ℝ) ^ 2 * (‖z‖ + r)
  have hr : 0 < r := by dsimp [r]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmajor : Summable (fun k : ℕ => C * (((k + 1 : ℕ) : ℝ) ^ (-z.re / 2 - 1))) := by
    exact ((summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-z.re / 2 - 1)) 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith))).mul_left C
  have hloc : DifferentiableOn ℂ (fun w : ℂ => ∑' k : ℕ, characterBlock q M k χ w)
      (Metric.ball z r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm hmajor
      (fun k => (differentiable_characterBlock q M k χ).differentiableOn) Metric.isOpen_ball
    intro k w hw
    have hw' : ‖w - z‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    have hre := Complex.abs_re_le_norm (w - z)
    have hwre : z.re / 2 ≤ w.re := by
      simp only [sub_re] at hre
      dsimp [r] at hw'
      have := (abs_le.mp hre).1
      linarith
    have hwp : 0 < w.re := by linarith
    have hwn : ‖w‖ ≤ ‖z‖ + r := by
      have h := norm_add_le (w - z) z
      have he : w - z + z = w := by ring
      rw [he] at h
      linarith
    have hp : (((k + 1 : ℕ) : ℝ) ^ (-w.re - 1)) ≤
        (((k + 1 : ℕ) : ℝ) ^ (-z.re / 2 - 1)) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · exact_mod_cast (by omega : 1 ≤ k + 1)
      · linarith
    have hm : (q : ℝ) ^ 2 * ‖w‖ ≤ C := by
      dsimp [C]
      exact mul_le_mul_of_nonneg_left hwn (sq_nonneg _)
    calc
      ‖characterBlock q M k χ w‖ ≤ (q : ℝ) ^ 2 * ‖w‖ *
          (((k + 1 : ℕ) : ℝ) ^ (-w.re - 1)) :=
            norm_characterBlock_le_simple M k χ hχ w hwp
      _ ≤ C * (((k + 1 : ℕ) : ℝ) ^ (-z.re / 2 - 1)) := by
        exact mul_le_mul hm hp (Real.rpow_nonneg (by positivity) _) hC
  exact (hloc.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

/-- Exact finite regrouping into complete blocks. -/
theorem sum_characterBlocks_eq_range (q M J : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) :
    (∑ k ∈ Finset.range J, characterBlock q M k χ s) =
      ∑ n ∈ Finset.range (J * q), χ (((M + 1 + n : ℕ)) : ZMod q) *
        (((M + 1 + n : ℕ)) : ℂ) ^ (-s) := by
  induction J with
  | zero => simp
  | succ J hJ =>
    rw [Finset.sum_range_succ, hJ, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    unfold characterBlock
    apply Finset.sum_congr rfl
    intro j hj
    have he : M + J * q + 1 + j = M + 1 + (J * q + j) := by omega
    rw [he]

#print axioms differentiable_characterBlock
#print axioms norm_characterBlock_le_simple
#print axioms summable_characterBlock
#print axioms differentiableOn_characterBlockSeries
#print axioms sum_characterBlocks_eq_range
end GPY.CharacterBlockSeries

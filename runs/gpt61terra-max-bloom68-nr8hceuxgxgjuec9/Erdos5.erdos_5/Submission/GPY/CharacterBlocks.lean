import Submission.GPY.ZetaEulerApprox
import Submission.GPY.CharacterLargeSieve

/-!
# Cancellation in complete blocks of a nonprincipal character

A nonprincipal Dirichlet character sums to zero over every complete residue
block.  Pairing this cancellation with a mean-value estimate for `n^(-s)`
gives an absolutely convergent block majorant in the open right half-plane.
This is an elementary prerequisite for nonprincipal L-function estimates; no
zero-free region or Siegel--Walfisz theorem is assumed.
-/

open Complex Real Set Filter Finset
open scoped Topology BigOperators
set_option maxHeartbeats 10000000
namespace GPY.CharacterBlocks
open GPY.CharacterLargeSieve

/-- Any complete translated residue block of a nonprincipal character sums
to zero. -/
theorem sum_character_block_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (a : ℕ) :
    (∑ j ∈ Finset.range q, χ ((a + j : ℕ) : ZMod q)) = 0 := by
  classical
  have hperm : (∑ z : ZMod q, χ ((a : ZMod q) + z)) = ∑ z : ZMod q, χ z :=
    Equiv.sum_comp (Equiv.addLeft (a : ZMod q)) (fun z => χ z)
  rw [sum_zmod_eq_range, sum_zmod_eq_range] at hperm
  have hzero : (∑ j ∈ Finset.range q, χ (j : ZMod q)) = 0 := by
    rw [← sum_zmod_eq_range]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  rw [← hperm] at hzero
  simpa only [Nat.cast_add] using hzero

/-- Mean-value bound for the complex power on the positive real axis. -/
theorem norm_cpow_sub_le (s : ℂ) (hs : 0 < s.re) (a x : ℝ)
    (ha : 0 < a) (hax : a ≤ x) :
    ‖(x : ℂ) ^ (-s) - (a : ℂ) ^ (-s)‖ ≤
      ‖s‖ * a ^ (-s.re - 1) * (x - a) := by
  have hs0 : s ≠ 0 := by intro he; subst s; simp at hs
  have hdiff : ∀ y ∈ Set.Icc a x,
      HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-s))
        ((-s) * (y : ℂ) ^ (-s - 1)) (Set.Icc a x) y := by
    intro y hy
    have hy : y ≠ 0 := (lt_of_lt_of_le ha hy.1).ne'
    exact (hasDerivAt_ofReal_cpow_const hy (neg_ne_zero.mpr hs0)).hasDerivWithinAt
  have hbound : ∀ y ∈ Set.Ico a x,
      ‖(-s) * (y : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro y hy
    have hyp : 0 < y := lt_of_lt_of_le ha hy.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hyp]
    simp only [neg_re, sub_re, one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hy.1 (by linarith)) (norm_nonneg s)
  exact norm_image_sub_le_of_norm_deriv_le_segment' hdiff hbound x ⟨hax, le_rfl⟩

/-- The `k`-th complete block of the shifted character Dirichlet series. -/
noncomputable def characterBlock (q M k : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range q,
    χ (((M + k * q + 1 + j : ℕ)) : ZMod q) *
      (((M + k * q + 1 + j : ℕ)) : ℂ) ^ (-s)

/-- Cancellation rewrites each block as a sum of power differences. -/
theorem characterBlock_eq_differences {q : ℕ} [NeZero q] (M k : ℕ)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) :
    characterBlock q M k χ s =
      ∑ j ∈ Finset.range q,
        χ (((M + k * q + 1 + j : ℕ)) : ZMod q) *
          ((((M + k * q + 1 + j : ℕ)) : ℂ) ^ (-s) -
            (((M + k * q + 1 : ℕ)) : ℂ) ^ (-s)) := by
  unfold characterBlock
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_character_block_zero χ hχ (M + k * q + 1), zero_mul, sub_zero]

/-- A complete block of a nonprincipal character costs only a first
power-difference. -/
theorem norm_characterBlock_le {q : ℕ} [NeZero q] (M k : ℕ)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    ‖characterBlock q M k χ s‖ ≤
      (q : ℝ) ^ 2 * ‖s‖ * (((M + k * q + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by
  let a : ℝ := ((M + k * q + 1 : ℕ) : ℝ)
  let B : ℝ := ‖s‖ * a ^ (-s.re - 1)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast (by omega : 0 < M + k * q + 1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpoint (j : ℕ) (hj : j ∈ Finset.range q) :
      ‖χ (((M + k * q + 1 + j : ℕ)) : ZMod q) *
        ((((M + k * q + 1 + j : ℕ)) : ℂ) ^ (-s) -
          (((M + k * q + 1 : ℕ)) : ℂ) ^ (-s))‖ ≤ B * (q : ℝ) := by
    let n : ℕ := M + k * q + 1 + j
    have hle : a ≤ (n : ℝ) := by dsimp [a, n]; push_cast; have := Nat.cast_nonneg (α := ℝ) j; linarith
    have hdist : (n : ℝ) - a ≤ (q : ℝ) := by
      have hjq : j < q := Finset.mem_range.mp hj
      dsimp [a, n]
      push_cast
      have hj' : (j : ℝ) ≤ q := by exact_mod_cast hjq.le
      linarith
    have hp := norm_cpow_sub_le s hs a (n : ℝ) ha hle
    have hp' : ‖(n : ℂ) ^ (-s) - (((M + k * q + 1 : ℕ)) : ℂ) ^ (-s)‖ ≤ B * (q : ℝ) := by
      calc
        _ ≤ B * ((n : ℝ) - a) := by simpa only [B, a, Complex.ofReal_natCast] using hp
        _ ≤ B * (q : ℝ) := mul_le_mul_of_nonneg_left hdist hB
    change ‖χ (n : ZMod q) * ((n : ℂ) ^ (-s) -
      (((M + k * q + 1 : ℕ)) : ℂ) ^ (-s))‖ ≤ B * (q : ℝ)
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖(n : ℂ) ^ (-s) - (((M + k * q + 1 : ℕ)) : ℂ) ^ (-s)‖ :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)
      _ ≤ B * (q : ℝ) := by simpa using hp'
  rw [characterBlock_eq_differences M k χ hχ s]
  calc
    _ ≤ ∑ j ∈ Finset.range q,
        ‖χ (((M + k * q + 1 + j : ℕ)) : ZMod q) *
          ((((M + k * q + 1 + j : ℕ)) : ℂ) ^ (-s) -
            (((M + k * q + 1 : ℕ)) : ℂ) ^ (-s))‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range q, B * (q : ℝ) := Finset.sum_le_sum hpoint
    _ = _ := by simp [B, a]; ring

#print axioms sum_character_block_zero
#print axioms norm_cpow_sub_le
#print axioms characterBlock_eq_differences
#print axioms norm_characterBlock_le
end GPY.CharacterBlocks

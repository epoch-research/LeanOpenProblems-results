import Submission.GPY.CharacterBlockSeries

/-!
# Nonprincipal L-functions as finite sums plus complete blocks

The block series is absolutely and locally uniformly convergent for
`Re s > 0`.  It agrees with the ordinary Dirichlet series for `Re s > 1`, so
analytic continuation identifies it with the nonprincipal L-function
throughout the right half-plane.  An explicit truncation bound follows from
the integral test.  All statements are unconditional.
-/

open Complex Real Set Filter Finset
open scoped Topology BigOperators
set_option maxHeartbeats 10000000
namespace GPY.CharacterBlockIdentity
open GPY.CharacterBlocks GPY.CharacterBlockSeries GPY.ZetaEulerApprox

/-- The first `M` terms of the character Dirichlet series. -/
noncomputable def characterPartial (q M : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range M, χ (((n + 1 : ℕ)) : ZMod q) * (((n + 1 : ℕ)) : ℂ) ^ (-s)

theorem differentiable_characterPartial (q M : ℕ) (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (characterPartial q M χ) := by
  unfold characterPartial
  apply Differentiable.fun_sum
  intro n hn
  have hn0 : (((n + 1 : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact (differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl hn0))

/-- A shifted L-series term at a positive integer, written as a negative
complex power. -/
theorem shifted_LSeries_term {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (M n : ℕ) :
    LSeries.term (fun k : ℕ => χ (k : ZMod q)) s (n + (M + 1)) =
      χ (((M + 1 + n : ℕ)) : ZMod q) * (((M + 1 + n : ℕ)) : ℂ) ^ (-s) := by
  rw [LSeries.term_of_ne_zero (by omega), Complex.cpow_neg, div_eq_mul_inv]
  have he : n + (M + 1) = M + 1 + n := by omega
  rw [he]

/-- In the half-plane of absolute convergence, the block sum equals the
ordinary shifted Dirichlet tail. -/
theorem blockSeries_eq_shifted_tsum_of_one_lt {q : ℕ} [NeZero q] (M : ℕ)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 1 < s.re) :
    characterBlockSeries q M χ s =
      ∑' n : ℕ, χ (((M + 1 + n : ℕ)) : ZMod q) * (((M + 1 + n : ℕ)) : ℂ) ^ (-s) := by
  have hS := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hshift : Summable (fun n : ℕ => χ (((M + 1 + n : ℕ)) : ZMod q) *
      (((M + 1 + n : ℕ)) : ℂ) ^ (-s)) := by
    have h := (summable_nat_add_iff (M + 1)).mpr hS
    exact h.congr (shifted_LSeries_term χ s M)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hmul : Tendsto (fun J : ℕ => J * q) atTop atTop :=
    tendsto_atTop_mono (fun J => Nat.le_mul_of_pos_right J hq) tendsto_id
  have ht := hshift.hasSum.tendsto_sum_nat.comp hmul
  have hb := (summable_characterBlock M χ hχ s (by linarith)).hasSum.tendsto_sum_nat
  have ht' : Tendsto (fun J : ℕ => ∑ k ∈ Finset.range J, characterBlock q M k χ s) atTop
      (𝓝 (∑' n : ℕ, χ (((M + 1 + n : ℕ)) : ZMod q) *
        (((M + 1 + n : ℕ)) : ℂ) ^ (-s))) := by
    apply ht.congr'
    filter_upwards [] with J
    exact (sum_characterBlocks_eq_range q M J χ s).symm
  exact tendsto_nhds_unique hb ht'

/-- The finite sum plus block series agrees with the L-function in the
absolute-convergence half-plane. -/
theorem LFunction_eq_partial_add_blocks_of_one_lt {q : ℕ} [NeZero q] (M : ℕ)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s = characterPartial q M χ s + characterBlockSeries q M χ s := by
  have hS := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hsplit := hS.sum_add_tsum_nat_add (M + 1)
  have hprefix : (∑ n ∈ Finset.range (M + 1), LSeries.term (fun k : ℕ => χ (k : ZMod q)) s n) =
      characterPartial q M χ s := by
    rw [Finset.sum_range_succ', LSeries.term_zero, add_zero]
    unfold characterPartial
    apply Finset.sum_congr rfl
    intro n hn
    have h := shifted_LSeries_term χ s 0 n
    simpa only [zero_add, Nat.add_comm] using h
  have htail : (∑' n : ℕ, LSeries.term (fun k : ℕ => χ (k : ZMod q)) s (n + (M + 1))) =
      characterBlockSeries q M χ s := by
    rw [blockSeries_eq_shifted_tsum_of_one_lt M χ hχ s hs]
    exact tsum_congr (shifted_LSeries_term χ s M)
  rw [hprefix, htail] at hsplit
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact hsplit.symm

/-- Analytic continuation identifies the nonprincipal L-function with its
finite sum and absolutely convergent complete-block tail for all `Re s > 0`. -/
theorem LFunction_eq_partial_add_blocks {q : ℕ} [NeZero q] (M : ℕ)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s = characterPartial q M χ s + characterBlockSeries q M χ s := by
  let U : Set ℂ := {s : ℂ | 0 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (fun s : ℂ => characterPartial q M χ s + characterBlockSeries q M χ s) U :=
    ((differentiable_characterPartial q M χ).differentiableOn.add
      (differentiableOn_characterBlockSeries M χ hχ)).analyticOnNhd hU
  have hconn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have htwo : (2 : ℂ) ∈ U := by norm_num [U]
  have hevent : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)]
      (fun s : ℂ => characterPartial q M χ s + characterBlockSeries q M χ s) := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have ht : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
    filter_upwards [hopen.mem_nhds ht] with w hw
    exact LFunction_eq_partial_add_blocks_of_one_lt M χ hχ w hw
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hconn htwo hevent hs

/-- Uniform explicit error term for a nonprincipal L-function, with a
conservative factor `q²` from complete-block cancellation. -/
theorem norm_LFunction_sub_partial_le {q : ℕ} [NeZero q] (M : ℕ) (hM : 1 ≤ M)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s - characterPartial q M χ s‖ ≤
      (q : ℝ) ^ 2 * ‖s‖ * (M : ℝ) ^ (-s.re) / s.re := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hst := summable_characterBlock M χ hχ s hs
  have hP : Summable (fun k : ℕ => (((k + M + 1 : ℕ) : ℝ) ^ (-s.re - 1))) := by
    have h := (summable_nat_add_iff (M + 1)).mpr
      (Real.summable_nat_rpow.mpr (show -s.re - 1 < -1 by linarith))
    simpa only [add_assoc] using h
  have hpoint (k : ℕ) : ‖characterBlock q M k χ s‖ ≤
      ((q : ℝ) ^ 2 * ‖s‖) * (((k + M + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by
    have ha : (0 : ℝ) < ((k + M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + M + 1)
    have hab : ((k + M + 1 : ℕ) : ℝ) ≤ ((M + k * q + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k + M + 1 ≤ M + k * q + 1 by nlinarith)
    have hp := Real.rpow_le_rpow_of_nonpos ha hab (show -s.re - 1 ≤ 0 by linarith)
    exact (norm_characterBlock_le M k χ hχ s hs).trans
      (mul_le_mul_of_nonneg_left hp (by positivity))
  have hmajor : (∑' k : ℕ, ‖characterBlock q M k χ s‖) ≤
      ((q : ℝ) ^ 2 * ‖s‖) * (∑' k : ℕ, (((k + M + 1 : ℕ) : ℝ) ^ (-s.re - 1))) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hpoint hst.norm (hP.mul_left _)
  have htail := rpow_tail_le M hM s.re hs
  rw [LFunction_eq_partial_add_blocks M χ hχ s hs, add_sub_cancel_left]
  calc
    _ ≤ (∑' k : ℕ, ‖characterBlock q M k χ s‖) := norm_tsum_le_tsum_norm hst.norm
    _ ≤ ((q : ℝ) ^ 2 * ‖s‖) * (∑' k : ℕ, (((k + M + 1 : ℕ) : ℝ) ^ (-s.re - 1))) := hmajor
    _ ≤ ((q : ℝ) ^ 2 * ‖s‖) * ((M : ℝ) ^ (-s.re) / s.re) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = _ := by ring

#print axioms differentiable_characterPartial
#print axioms blockSeries_eq_shifted_tsum_of_one_lt
#print axioms LFunction_eq_partial_add_blocks_of_one_lt
#print axioms LFunction_eq_partial_add_blocks
#print axioms norm_LFunction_sub_partial_le
end GPY.CharacterBlockIdentity

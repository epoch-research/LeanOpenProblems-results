import Submission.Maynard.PrimeDetector

/-!
# The exact local-main-term input for a positive Maynard moment

The progression and mass remainders have already been bounded
unconditionally.  This module combines those bounds and shows that a
strictly positive, quantitatively sufficient *local main-term margin*
forces the actual multidimensional detector to be positive.  Constructing
coefficients and proving that margin (the central Maynard variational/local
analysis) is not done in this file.
-/

open Filter Finset Real
open scoped Topology BigOperators

namespace Maynard.LocalMargin

open Maynard.MultiSieve Maynard.MultiProgressions Maynard.MultiBV Maynard.MultiMass
open GPY.ScaleBounds GPY.Bridge

/-- The finite arithmetic main-term difference to be made positive. -/
noncomputable def localMargin {k : ℕ} (X : ℕ) (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) : ℝ :=
  (∑ i : Fin k, primeMain X D coeff h i) -
    Real.log (3 * (X : ℝ)) * massMain X D coeff h

/-- An elementary uniform comparison between the prime-log cutoff and
`1+log X`. -/
theorem log_three_le_two_logScale (X : ℕ) (hX : 1 ≤ X) :
    Real.log (3 * (X : ℝ)) ≤ 2 * logScale X := by
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlog3 : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  rw [Real.log_mul (by norm_num) (ne_of_gt hXp)]
  have hx := Real.log_natCast_nonneg X
  dsimp [logScale]
  linarith

/-- A sufficient local margin, with an explicit error budget, forces the
true prime-log moment to beat the mass.  The eventual statement is uniform
in all tuples and all squarefree-product coefficient supports satisfying the
displayed fixed-power and logarithmic bounds. -/
theorem eventually_thetaMoment_of_local_margin (δ : ℝ) (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (k b t : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (D : Finset (Fin k → ℕ))
      (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ),
      (∀ d ∈ D, ∀ j, 0 < d j) →
      (∀ d ∈ D, (∏ j, d j) ≤ level δ X) →
      (∀ d ∈ D, Squarefree (∏ j, d j)) →
      (∀ d ∈ D, |coeff d| ≤ logScale X ^ b) →
      (∀ i, h i ≤ X) →
      (4 * (k : ℝ) + 2) * ((X : ℝ) / logScale X ^ t) < localMargin X D coeff h →
      Real.log (3 * (X : ℝ)) * mass (Finset.Ioc X (2 * X)) D coeff h <
        ∑ i : Fin k, thetaMoment X D coeff h i := by
  have hp := eventually_thetaMoment_error_le δ hδ hδq k b t
  have hm := eventually_mass_error_le δ hδ.le k b (t + 1)
  filter_upwards [eventually_ge_atTop 1, hp, hm] with X hX hprime hmass
  intro D coeff h hpos hR hsq hcoeff hshift hmargin
  let L := logScale X
  let W := Real.log (3 * (X : ℝ))
  let E : ℝ := (X : ℝ) / L ^ t
  let F : ℝ := (X : ℝ) / L ^ (t + 1)
  have hLp : 0 < L := by have := logScale_ge_one X; dsimp [L]; linarith
  have hW0 : 0 ≤ W := by
    dsimp [W]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.log_natCast_nonneg (3 * X)
  have hWle : W ≤ 2 * L := log_three_le_two_logScale X hX
  have hF0 : 0 ≤ F := by dsimp [F]; positivity
  have hmasserr := hmass D coeff h hpos hR hcoeff
  have hmassle : mass (Finset.Ioc X (2 * X)) D coeff h ≤ massMain X D coeff h + F := by
    have hh := (abs_le.mp hmasserr).2
    linarith
  have hmassmul : W * mass (Finset.Ioc X (2 * X)) D coeff h ≤
      W * massMain X D coeff h + 2 * E := by
    have ha := mul_le_mul_of_nonneg_left hmassle hW0
    have hb := mul_le_mul_of_nonneg_right hWle hF0
    have heq : 2 * L * F = 2 * E := by
      dsimp [F, E]
      rw [pow_succ]
      field_simp
    linarith
  have hprimele : (∑ i : Fin k, primeMain X D coeff h i) ≤
      (∑ i : Fin k, thetaMoment X D coeff h i) + (k : ℝ) * (4 * E) := by
    calc
      _ ≤ ∑ i : Fin k, (thetaMoment X D coeff h i + 4 * E) := by
        apply Finset.sum_le_sum
        intro i hi
        have herr := hprime D coeff h i hpos hR hsq hcoeff (hshift i)
        have hlo := (abs_le.mp herr).1
        have hlo' : -(4 * E) ≤ thetaMoment X D coeff h i - primeMain X D coeff h i := by
          simpa only [E, L, mul_div_assoc] using hlo
        linarith
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (4 * (k : ℝ) + 2) * E <
    (∑ i : Fin k, primeMain X D coeff h i) - W * massMain X D coeff h at hmargin
  change W * mass (Finset.Ioc X (2 * X)) D coeff h < _
  nlinarith

/-- At cofinally many scales, any family of coefficients satisfying the
verified remainder hypotheses and the explicit local margin gives bounded
consecutive prime gaps for a fixed injective tuple. -/
theorem bounded_gaps_of_cofinal_local_margin {k H b t : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (h : Fin k → ℕ) (hinj : Function.Injective h) (hshift : ∀ i, h i ≤ H)
    (hlocal : ∃ᶠ X : ℕ in atTop, ∃ (D : Finset (Fin k → ℕ))
      (coeff : (Fin k → ℕ) → ℝ),
      (∀ d ∈ D, ∀ j, 0 < d j) ∧
      (∀ d ∈ D, (∏ j, d j) ≤ level δ X) ∧
      (∀ d ∈ D, Squarefree (∏ j, d j)) ∧
      (∀ d ∈ D, |coeff d| ≤ logScale X ^ b) ∧
      (4 * (k : ℝ) + 2) * ((X : ℝ) / logScale X ^ t) < localMargin X D coeff h) :
    ∀ N : ℕ, ∃ m ≥ N, primeGap m ≤ H := by
  apply Maynard.PrimeDetector.cofinal_bounded_gaps_of_thetaMoments h hinj hshift
  have hevent := eventually_thetaMoment_of_local_margin δ hδ hδq k b t
  have hlarge : ∀ᶠ X : ℕ in atTop, H ≤ X := eventually_ge_atTop H
  apply (hlocal.and_eventually (hevent.and hlarge)).mono
  intro X hX
  obtain ⟨⟨D, coeff, hp, hr, hs, hc, hl⟩, hw, hbig⟩ := hX
  exact ⟨D, coeff, hw D coeff h hp hr hs hc (fun i => (hshift i).trans hbig) hl⟩

#print axioms log_three_le_two_logScale
#print axioms eventually_thetaMoment_of_local_margin
#print axioms bounded_gaps_of_cofinal_local_margin

end Maynard.LocalMargin

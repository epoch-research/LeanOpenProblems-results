import Submission.Maynard.OutsideMainBound

/-!
# An initial interval of consecutive normalized prime-gap limits

The reduced-wheel distance average proves the previously isolated outside
main-term bound for the sparse power-of-two dilates.  Combining it with the
verified Maynard weighted pair supply, the summed outside-prime BV remainder,
and Pintz's closed-set argument yields an unconditional positive initial
interval in the *exact* `primeGap n / log n` normalization.

The endpoint is qualitative and is not computed.  This result does not
prove that every nonnegative real is a normalized prime-gap limit.
-/

open Filter Finset Set Real
open scoped BigOperators Topology

set_option maxRecDepth 32768

namespace Maynard.PintzInterval

open Maynard.OutsideMainBound Maynard.OutsiderReduction Maynard.WeightedPintz
open Maynard.WeightedSupply Maynard.SmoothDilates Maynard.PrimeDifferenceLimits
open Maynard.MovingDetector Maynard.GrowingWheel Maynard.SeparatedLocal
open Maynard.PresieveMassLimit GPY.ScaleBounds

/-- On the tower scales, the sparse-grid bound gives the required bound on
the maximum tuple shift. -/
theorem tower_dilated_width_le (b t : ℕ) (a : Fin 10000 → ℕ) (η : ℝ)
    (hbt : b ≤ t) (hX : 2 ≤ tower t)
    (hgrid : ∀ i, (a i : ℝ) * gridStep b ≤ η) :
    (tupleWidth (dilatedTuple b a (tower t)) : ℝ) ≤
      η * Real.log (tower t : ℝ) := by
  classical
  let h := dilatedTuple b a (tower t)
  have hlog : 0 < Real.log (tower t : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < tower t by omega))
  have hnorm (i : Fin 10000) : (h i : ℝ) / Real.log (tower t : ℝ) =
      (a i : ℝ) * gridStep b := by
    dsimp [h, dilatedTuple]
    rw [Nat.cast_mul, mul_div_assoc, twoDilate_tower_ratio hbt]
  have hnonempty : (Finset.univ : Finset (Fin 10000)).Nonempty :=
    ⟨0, Finset.mem_univ _⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Fin 10000)) hnonempty h
  have hbound : (h i : ℝ) ≤ η * Real.log (tower t : ℝ) := by
    apply (div_le_iff₀ hlog).mp
    rw [hnorm]
    exact hgrid i
  have heq : tupleWidth h = h i := hmax
  change (tupleWidth h : ℝ) ≤ η * Real.log (tower t : ℝ)
  rw [heq]
  exact hbound

/-- The precise previously isolated sparse outside-main estimate is now a
theorem for every positive window length. -/
theorem sparse_outside_main_bound (η : ℝ) (hη : 0 < η) :
    SparseOutsideMainBound η (outsideMainConstant 10000) := by
  apply Filter.Eventually.of_forall
  intro b a hmono hmul hgrid
  let h := dilatedTuple b a
  have hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X) :=
    eventually_separates_dilates a hmono.injective (twoDilate b)
      (eventually_twoDilate_support b)
  have hmain := eventually_sum_outsiderMain_le (k := 10000) (1 / 200 : ℝ) η
    (by norm_num) hη detectorProfile detectorProfile_spec.1
  have hsepTower := tendsto_tower.eventually hsep
  have hmainTower := tendsto_tower.eventually hmain
  have hevent : ∀ᶠ t : ℕ in atTop,
      sampledOutsideMain (tower t) (movingResidue h (tower t)) (h (tower t)) ≤
        outsideMainConstant 10000 * η *
          massScale (1 / 200 : ℝ) 10000 (tower t) * Real.log (tower t : ℝ) := by
    filter_upwards [hsepTower, hmainTower, eventually_ge_atTop b,
      tendsto_tower.eventually_ge_atTop 2] with t hs hm ht hX
    have hw := tower_dilated_width_le b t a η ht hX hgrid
    have hb := hm (movingResidue h (tower t)) (h (tower t)) hs hw
    exact hb
  exact hevent.frequently

/-- A positive window with a strict budget below the verified Maynard pair
supply.  The constant is explicit in terms of the constructed test and the
finite outsider majorant, though no decimal lower bound is claimed. -/
noncomputable def pintzWindow : ℝ :=
  pairFraction / (2 * (outsideMainConstant 10000 + 1))

theorem pintzWindow_pos : 0 < pintzWindow := by
  unfold pintzWindow
  exact div_pos pairFraction_pos (by
    have := outsideMainConstant_nonneg 10000
    linarith)

theorem pintzWindow_budget :
    outsideMainConstant 10000 * pintzWindow < pairFraction := by
  let B := outsideMainConstant 10000
  have hB : 0 ≤ B := outsideMainConstant_nonneg 10000
  have hden : 0 < 2 * (B + 1) := by linarith
  change B * (pairFraction / (2 * (B + 1))) < pairFraction
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ hden).2
  have hp := pairFraction_pos
  nlinarith [mul_nonneg hB hp.le]

/-- **Pintz initial interval, in the exact specification normalization.**
There exists `c > 0` such that every `C ∈ [0,c]` is obtained as a limit of
`primeGap (n i) / log (n i)` along a strictly increasing sequence of indices.
No conditional sieve input occurs in this theorem. -/
theorem initial_subsequences :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 C) :=
  initial_subsequences_of_sparse_outside_main pintzWindow_pos pintzWindow_budget
    (sparse_outside_main_bound pintzWindow pintzWindow_pos)

/-- Equivalent set formulation for the exact specification's cluster set. -/
theorem initial_interval :
    ∃ c : ℝ, 0 < c ∧ Set.Icc 0 c ⊆ Erdos5.limitPointSet := by
  obtain ⟨c, hc, hseq⟩ := initial_subsequences
  refine ⟨c, hc, ?_⟩
  intro C hC
  obtain ⟨n, hn, hlim⟩ := hseq C hC.1 hC.2
  change MapClusterPt C atTop Erdos5.normalizedGap
  apply MapClusterPt.of_comp hn.tendsto_atTop
  simpa only [Function.comp_def] using hlim.mapClusterPt

#print axioms tower_dilated_width_le
#print axioms sparse_outside_main_bound
#print axioms pintzWindow_pos
#print axioms pintzWindow_budget
#print axioms initial_subsequences
#print axioms initial_interval

end Maynard.PintzInterval

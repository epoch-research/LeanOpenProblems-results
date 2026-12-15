import Submission.Maynard.GeneralUniform
import Submission.Maynard.CantelliWitness

/-!
# Short consecutive tuples in 1,476 dimensions

The one-sided Cantelli variational witness can be inserted into the fully general
weighted outside-prime deletion theorem.  This produces a positive short
window for uniform wheel-separated consecutive-prime tuples of size 1,476.
The same sparse-grid argument gives a 1,476-position local difference
property for the actual consecutive normalized prime-gap limit set.
The window is qualitative and the wheel-separation restriction is essential.
-/

open Filter Finset Set Real
open scoped BigOperators Topology BoundedContinuousFunction

set_option maxRecDepth 32768

namespace Maynard.CantelliConsecutive

open Maynard.GeneralConsecutive Maynard.GeneralUniform Maynard.CantelliWitness
open Maynard.SimplexScale Maynard.PiecewiseTest Maynard.GrowingWheel
open Maynard.SeparatedLocal Maynard.SmoothDilates Maynard.PrimeDifferenceLimits
open Maynard.GridGeometry Maynard.LimitGeometry Maynard.SparsePintz
open Maynard.WeightedPintz GPY.SelbergBridge

/-- A fixed 1,476-dimensional profile with a strict detector margin. -/
noncomputable def detectorProfile : (Fin 1476 → ℝ) →ᵇ ℝ :=
  Classical.choose Maynard.CantelliWitness.exists_detector_witness

theorem detectorProfile_spec :
    (∀ x, 0 ≤ detectorProfile x ∧ detectorProfile x ≤ 1) ∧
    Function.support detectorProfile ⊆ simplex 1476 ∧
    unitMass 1476 detectorProfile < ((1 / 4 : ℝ) - 1 / 200) *
      ∑ i : Fin 1476, unitSliceJ 1475 detectorProfile i :=
  Classical.choose_spec Maynard.CantelliWitness.exists_detector_witness

/-- A positive window obtained from the 1,476-dimensional detector and the
uniform outside-prime majorant. -/
noncomputable def cantelliWindow : ℝ :=
  detectorWindow (1 / 200 : ℝ) detectorProfile

theorem cantelliWindow_pos : 0 < cantelliWindow :=
  detectorWindow_pos detectorProfile_spec.2.2

theorem cantelliWindow_budget :
    Maynard.OutsideMainBound.outsideMainConstant 1476 * cantelliWindow <
      Maynard.GeneralWeightedSupply.pairFraction (1 / 200 : ℝ) detectorProfile :=
  detectorWindow_budget detectorProfile_spec.2.2

/-- Uniform short-window consecutive tuple theorem in 1,476 dimensions.
It does not assert the unrestricted theorem for arbitrary moving tuples. -/
theorem eventually_uniform_short_separated :
    ∀ᶠ X : ℕ in atTop, ∀ a : Fin 1476 → ℕ,
      SeparatesDifferences a (wheel X) → Function.Injective a →
      Admissible (Finset.univ.image a) →
      (tupleWidth a : ℝ) ≤ cantelliWindow * Real.log (X : ℝ) →
      ∃ n ∈ Finset.Ioc X (2 * X), ∃ i j : Fin 1476, a i < a j ∧
        (n + a i).Prime ∧ (n + a j).Prime ∧
        ∀ r : ℕ, n + a i < r → r < n + a j → ¬ r.Prime :=
  eventually_uniform_short_separated_of_score (m := 1475) (1 / 200 : ℝ)
    (by norm_num) (by norm_num) detectorProfile detectorProfile_spec.1
    detectorProfile_spec.2.1 detectorProfile_spec.2.2 cantelliWindow cantelliWindow_pos
    cantelliWindow_budget

/-- On a tower scale, a bounded grid tuple has the corresponding logarithmic
width. -/
theorem tower_dilated_width_le (b t : ℕ) (a : Fin 1476 → ℕ) (η : ℝ)
    (hbt : b ≤ t) (hX : 2 ≤ tower t)
    (hgrid : ∀ i, (a i : ℝ) * gridStep b ≤ η) :
    (tupleWidth (fun i => a i * twoDilate b (tower t)) : ℝ) ≤
      η * Real.log (tower t : ℝ) := by
  classical
  let h : Fin 1476 → ℕ := fun i => a i * twoDilate b (tower t)
  have hlog : 0 < Real.log (tower t : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < tower t by omega))
  have hnorm (i : Fin 1476) : (h i : ℝ) / Real.log (tower t : ℝ) =
      (a i : ℝ) * gridStep b := by
    dsimp [h]
    rw [Nat.cast_mul, mul_div_assoc, twoDilate_tower_ratio hbt]
  have hnonempty : (Finset.univ : Finset (Fin 1476)).Nonempty :=
    ⟨0, Finset.mem_univ _⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Fin 1476)) hnonempty h
  have hbound : (h i : ℝ) ≤ η * Real.log (tower t : ℝ) := by
    apply (div_le_iff₀ hlog).mp
    rw [hnorm]
    exact hgrid i
  have heq : tupleWidth h = h i := hmax
  change (tupleWidth h : ℝ) ≤ η * Real.log (tower t : ℝ)
  rw [heq]
  exact hbound

/-- Each fixed admissible factorial-grid tuple in the sharp window has
consecutive prime entries on every sufficiently large tower scale. -/
theorem eventually_sparse_grid_consecutive
    (b : ℕ) (a : Fin 1476 → ℕ)
    (hmono : StrictMono a)
    (hmul : ∀ i, Nat.factorial 1476 ∣ a i)
    (hgrid : ∀ i, (a i : ℝ) * gridStep b ≤ cantelliWindow) :
    ∀ᶠ t : ℕ in atTop, ∃ i j : Fin 1476, i < j ∧ ∃ n : ℕ,
      tower t ≤ n ∧ n ≤ 2 * tower t ∧
      a i * twoDilate b (tower t) < a j * twoDilate b (tower t) ∧
      (n + a i * twoDilate b (tower t)).Prime ∧
      (n + a j * twoDilate b (tower t)).Prime ∧
      ∀ r : ℕ, n + a i * twoDilate b (tower t) < r →
        r < n + a j * twoDilate b (tower t) → ¬ r.Prime := by
  let h : ℕ → Fin 1476 → ℕ := fun X i => a i * twoDilate b X
  have hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X) :=
    eventually_separates_dilates a hmono.injective (twoDilate b)
      (eventually_twoDilate_support b)
  have hu := tendsto_tower.eventually eventually_uniform_short_separated
  have hs := tendsto_tower.eventually hsep
  filter_upwards [hu, hs, eventually_ge_atTop b,
    tendsto_tower.eventually_ge_atTop 2] with t huX hsX ht hX
  have hinj : Function.Injective (h (tower t)) := by
    intro i j hij
    apply hmono.injective
    exact Nat.mul_right_cancel (twoDilate_pos b (tower t)) hij
  have hadm : Admissible (Finset.univ.image (h (tower t))) :=
    dilates_admissible a hmono.injective hmul (twoDilate_pos b (tower t))
  have hw := tower_dilated_width_le b t a cantelliWindow ht hX hgrid
  obtain ⟨n, hn, i, j, hij, hp, hq, hvoid⟩ := huX (h (tower t)) hsX hinj hadm hw
  have hindices : i < j := by
    have hcoeff : a i < a j := (Nat.mul_lt_mul_right (twoDilate_pos b (tower t))).mp hij
    exact (hmono.lt_iff_lt).1 hcoeff
  exact ⟨i, j, hindices, n, (Finset.mem_Ioc.mp hn).1.le, (Finset.mem_Ioc.mp hn).2,
    hij, hp, hq, hvoid⟩

/-- Factorial-grid difference property for actual consecutive prime-gap
limits, in the positive sharp window. -/
theorem gap_grid_property : GridDifferenceProperty Erdos5.limitPointSet 1476 cantelliWindow := by
  apply Filter.Eventually.of_forall
  intro b a hmono hmul hbound
  have hfreq0 := (eventually_sparse_grid_consecutive b a hmono hmul hbound).frequently
  have hfreq1 : ∃ᶠ t : ℕ in atTop,
      ∃ ij : Fin 1476 × Fin 1476, ij.1 < ij.2 ∧ ∃ n : ℕ,
        tower t ≤ n ∧ n ≤ 2 * tower t ∧
        a ij.1 * twoDilate b (tower t) < a ij.2 * twoDilate b (tower t) ∧
        (n + a ij.1 * twoDilate b (tower t)).Prime ∧
        (n + a ij.2 * twoDilate b (tower t)).Prime ∧
        ∀ r : ℕ, n + a ij.1 * twoDilate b (tower t) < r →
          r < n + a ij.2 * twoDilate b (tower t) → ¬ r.Prime := by
    apply hfreq0.mono
    intro t ht
    obtain ⟨i, j, hij, hn⟩ := ht
    exact ⟨(i, j), hij, hn⟩
  obtain ⟨ij, hijfreq⟩ := Filter.frequently_exists.1 hfreq1
  obtain ⟨t, ht⟩ := hijfreq.exists
  have hij : ij.1 < ij.2 := ht.1
  have hfreq := hijfreq.mono (fun _ hh => hh.2)
  have hratio (i : Fin 1476) : Tendsto (fun t : ℕ =>
      ((a i * twoDilate b (tower t) : ℕ) : ℝ) / Real.log (tower t : ℝ))
      atTop (𝓝 ((a i : ℝ) * gridStep b)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop b] with t ht
    rw [Nat.cast_mul, mul_div_assoc, twoDilate_tower_ratio ht]
  have hsize : ∀ᶠ t : ℕ in atTop, a ij.1 * twoDilate b (tower t) ≤ tower t := by
    have hh := eventually_dilates_le_scale a (twoDilate b) ((Real.log 2)⁻¹)
      (inv_nonneg.mpr (Real.log_nonneg (by norm_num))) (eventually_twoDilate_size b)
    exact (tendsto_tower.eventually hh).mono (fun t ht => ht ij.1)
  have hmem := cluster_of_scaled_moving_endpoints tendsto_tower (hratio ij.1)
    (hratio ij.2) hsize hfreq
  exact ⟨ij.1, ij.2, hij, by simpa only [sub_mul] using hmem⟩

/-- Every 1,476 distinct positions in `[0,a]`, for `a` no larger than the
positive sharp window, have a difference in the exact consecutive-gap limit
set. -/
theorem gap_local_differences (a : ℝ) (ha : a ≤ cantelliWindow) :
    LocalDifferenceProperty Erdos5.limitPointSet a 1476 :=
  local_differences_of_grid isClosed_setOfPred_clusterPt ha gap_grid_property

/-- A dimension-improved unconditional local finite-difference theorem for
consecutive normalized prime gaps. -/
theorem exists_positive_window_with_local_differences :
    ∃ η : ℝ, 0 < η ∧ ∀ a : ℝ, a ≤ η →
      LocalDifferenceProperty Erdos5.limitPointSet a 1476 :=
  ⟨cantelliWindow, cantelliWindow_pos, gap_local_differences⟩

#print axioms cantelliWindow_pos
#print axioms eventually_uniform_short_separated
#print axioms eventually_sparse_grid_consecutive
#print axioms gap_local_differences
#print axioms exists_positive_window_with_local_differences

end Maynard.CantelliConsecutive

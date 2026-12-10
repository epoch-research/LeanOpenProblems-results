import Submission.BadMassUpper2
import Submission.GoodThresholds15
import Submission.CleanToUpper15

/-!
# From fixed-size local forcing to uniform clean-path abundance

The canonical heavy-path estimate supplies a one-coordinate threshold update.
Prefix congruence converts it to the tail-extension interface of the finite
threshold recursion.  All path thresholds and the common degree cutoff are
chosen before the host order, degree scale, and graph.

The reservoir size in `LocalForcing` is fixed before its density parameter.
No monotonicity of an intermediate history is needed for the stage adapters.
-/

namespace Erdos571.HeavyToClean15

open SimpleGraph GoodPaths24 BadMassUpper2 GoodThresholds15 ThresholdRecursion26

universe v

variable {W : Type v}

/-- The canonical finite-host estimate, repackaged in the parent's eventual
bad-mass interface.  The degree cutoff is independent of the host size. -/
theorem exists_eventualBadMass_update_of_local_forcing
    (H : SimpleGraph W) {j R : ℕ} (hj : 2 ≤ j)
    (hforce : LocalForcing.{0, v} H j R) (f : ℕ → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, f (j - 1) ≤ M ∧
      EventualBadMass H ε j (Function.update f j M) := by
  obtain ⟨M, hM, D₀, _hD₀, hbound⟩ :=
    BadMassUpper2.exists_update_threshold_fin H hj hforce f hε
  refine ⟨M, hM, D₀, ?_⟩
  intro N D G hD hdeg hfree
  exact hbound N D hD G hdeg hfree

/-- Changing the future thresholds to a constant tail does not change the
current bad-path family, so the stage estimate fits the parent's recursion. -/
theorem exists_eventualBadMass_extend_of_local_forcing
    (H : SimpleGraph W) {j R : ℕ} (hj : 2 ≤ j)
    (hforce : LocalForcing.{0, v} H j R) (f : ℕ → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, f (j - 1) ≤ M ∧
      EventualBadMass H ε j (extendThreshold f j M) := by
  obtain ⟨M, hM, hbad⟩ :=
    exists_eventualBadMass_update_of_local_forcing H hj hforce f hε
  refine ⟨M, hM, ?_⟩
  exact (eventualBadMass_congr H ε j
    (fun i hi => extendThreshold_eq_update_on f j M hi)).mpr hbad

open scoped Classical in
/-- Fixed-reservoir local forcing at each relevant length supplies one positive
monotone threshold sequence and one degree cutoff, uniformly over all hosts.
This has exactly the conclusion of `GoodThresholds15.exists_clean_thresholds`.
-/
theorem exists_clean_thresholds_of_local_forcing
    (H : SimpleGraph W) (K L n : ℕ) (hK : 1 ≤ K)
    (hforce : ∀ j, 2 ≤ j → j ≤ L → ∃ R, LocalForcing.{0, v} H j R) :
    ∃ f : ℕ → ℕ, ∃ δ₀ : ℕ, Monotone f ∧ f 0 = 1 ∧ f 1 = 1 ∧
      (∀ i, 1 ≤ f i) ∧ 1 ≤ δ₀ ∧
      ∀ (N δ : ℕ) (G : SimpleGraph (Fin N)), δ₀ ≤ δ →
        (∀ v, δ ≤ G.degree v) → (∀ v, G.degree v ≤ K * δ) → H.Free G →
        (N : ℝ) * (δ : ℝ) ^ n ≤
          (2 : ℝ) ^ (n + 1) * (locallyGoodSequences G f L n).card := by
  apply GoodThresholds15.exists_clean_thresholds H K L n hK
  intro j hj hjL f _hf _hf0 _hf1
  obtain ⟨R, hR⟩ := hforce j hj hjL
  exact exists_eventualBadMass_extend_of_local_forcing H hj hR f
    (cleaningError_pos hK)

/-- The clean-count input for the parent's upper-bound integration, with the
same monotonicity, normalization, and positivity required of the thresholds. -/
theorem cleanPathAbundance_of_local_forcing
    (H : SimpleGraph W) (L n : ℕ)
    (hforce : ∀ j, 2 ≤ j → j ≤ L → ∃ R, LocalForcing.{0, v} H j R) :
    CleanToUpper15.CleanPathAbundance H L n
      (fun f => Monotone f ∧ f 0 = 1 ∧ f 1 = 1 ∧ ∀ i, 1 ≤ f i) := by
  intro K hK
  obtain ⟨f, δ₀, hf, hf0, hf1, hfpos, hδ₀, hclean⟩ :=
    exists_clean_thresholds_of_local_forcing H K L n hK hforce
  exact ⟨f, δ₀, ⟨hf, hf0, hf1, hfpos⟩, hδ₀, hclean⟩

end Erdos571.HeavyToClean15

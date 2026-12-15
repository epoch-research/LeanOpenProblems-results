import Submission.Maynard.WeightedRemoval
import Submission.Maynard.SparsePintz

/-!
# A one-estimate weighted reduction toward Pintz's interval

The Maynard moment calculation already gives a fixed positive weighted supply
of two-prime translations for the sparse smooth-dilate tuples.  Consequently
it is enough to bound the summed weight of outside-prime events below that
supply.  `SparseWeightedOutsiders` is an explicit proposition for that analytic
estimate.  This module proves its sufficiency but does not postulate it; the
later `PintzInterval` and `UniformConsecutive` modules establish the required
sparse special case using the now-proved outside local-form average.
-/

open Filter Finset Set Real
open scoped BigOperators Topology

namespace Maynard.WeightedPintz

open Maynard.MultiSieve Maynard.CoefficientSupport Maynard.PresieveMassLimit
open Maynard.MovingDetector Maynard.GrowingWheel Maynard.SeparatedLocal
open Maynard.SmoothDilates Maynard.PrimeDifferenceLimits Maynard.SparsePintz
open Maynard.WeightedSupply Maynard.WeightedRemoval GPY.Bridge GPY.ScaleBounds

/-- The smooth moving tuple on the ambient scale. -/
noncomputable def dilatedTuple (b : ℕ) (a : Fin 10000 → ℕ) : ℕ → Fin 10000 → ℕ :=
  fun X i => a i * twoDilate b X

/-- The largest shift of a finite tuple. -/
def tupleWidth {k : ℕ} (h : Fin k → ℕ) : ℕ := Finset.univ.sup h

theorem tuple_le_width {k : ℕ} (h : Fin k → ℕ) (i : Fin k) : h i ≤ tupleWidth h :=
  Finset.le_sup (Finset.mem_univ i)

/-- The total sampled Maynard weight of outside-prime events in the tuple's
convex window.  Events are counted with multiplicity. -/
noncomputable def sampledOutsideWeight (X v : ℕ) (h : Fin 10000 → ℕ) : ℝ :=
  outsideWeight (activeBases X v) (tupleWidth h)
    (validVectors 10000 (level (1 / 200 : ℝ) X) (wheel X))
    (sampledCoefficient (level (1 / 200 : ℝ) X) (wheel X) detectorProfile) h

/-- The remaining weighted outside-prime estimate, restricted to the sparse
factorial-grid tuples.  For every fixed mesh and tuple it need only hold on a
cofinal set of tower scales.  It is a proposition, not a theorem or an axiom. -/
def SparseWeightedOutsiders (η B : ℝ) : Prop :=
  ∀ᶠ b : ℕ in atTop, ∀ a : Fin 10000 → ℕ,
    StrictMono a → (∀ i, Nat.factorial 10000 ∣ a i) →
    (∀ i, (a i : ℝ) * gridStep b ≤ η) →
    ∃ᶠ t : ℕ in atTop,
      sampledOutsideWeight (tower t) (movingResidue (dilatedTuple b a) (tower t))
        (dilatedTuple b a (tower t)) ≤
          B * η * massScale (1 / 200 : ℝ) 10000 (tower t)

/-- The actual detector provides a positive weighted pair supply for each
fixed sparse-grid tuple on every sufficiently large tower scale. -/
theorem eventually_sparse_pair_weight_lower (b : ℕ) (a : Fin 10000 → ℕ)
    (hmono : StrictMono a) (hmul : ∀ i, Nat.factorial 10000 ∣ a i) :
    ∀ᶠ t : ℕ in atTop,
      pairFraction * massScale (1 / 200 : ℝ) 10000 (tower t) <
        sampledPairWeight (tower t) (movingResidue (dilatedTuple b a) (tower t))
          (dilatedTuple b a (tower t)) := by
  let h := dilatedTuple b a
  have hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X) :=
    eventually_separates_dilates a hmono.injective (twoDilate b) (eventually_twoDilate_support b)
  have hshift : ∀ᶠ X : ℕ in atTop, ∀ i, h X i ≤ X :=
    eventually_dilates_le_scale a (twoDilate b) (Real.log 2)⁻¹
      (inv_nonneg.mpr (Real.log_nonneg (by norm_num))) (eventually_twoDilate_size b)
  have hadm : ∀ᶠ X : ℕ in atTop,
      GPY.SelbergBridge.Admissible (Finset.univ.image (h X)) := by
    filter_upwards [] with X
    exact dilates_admissible a hmono.injective hmul (twoDilate_pos b X)
  have hpair := eventually_sampledPairWeight_lower h hsep hshift hadm
  exact tendsto_tower.eventually hpair

/-- The single displayed outside-prime bound, when strictly smaller than the
verified pair supply, supplies the sparse consecutive-prime property. -/
theorem sparse_consecutive_of_weighted_outsiders {η B : ℝ}
    (hmargin : B * η < pairFraction) (hout : SparseWeightedOutsiders η B) :
    SparseGridConsecutive η := by
  filter_upwards [hout] with b hb
  intro a hmono hmul hbound
  let h := dilatedTuple b a
  have hpair := eventually_sparse_pair_weight_lower b a hmono hmul
  have hfreq := (hb a hmono hmul hbound).and_eventually
    (hpair.and (tendsto_tower.eventually_ge_atTop 1))
  apply hfreq.mono
  intro t ht
  obtain ⟨houtt, hpairt, hX⟩ := ht
  let X := tower t
  let v := movingResidue h X
  let D := validVectors 10000 (level (1 / 200 : ℝ) X) (wheel X)
  let coeff := sampledCoefficient (level (1 / 200 : ℝ) X) (wheel X) detectorProfile
  have hscale : 0 < massScale (1 / 200 : ℝ) 10000 X := massScale_pos (by omega)
  have hbudget : outsideWeight (activeBases X v) (tupleWidth (h X)) D coeff (h X) <
      pairWeight (activeBases X v) D coeff (h X) := by
    change sampledOutsideWeight X v (h X) < sampledPairWeight X v (h X)
    exact houtt.trans_lt ((mul_lt_mul_of_pos_right hmargin hscale).trans hpairt)
  have hinj : Function.Injective (h X) := by
    intro i j hij
    apply hmono.injective
    exact Nat.mul_right_cancel (twoDilate_pos b X) hij
  obtain ⟨n, hn, i, j, hlt, hp, hq, hvoid⟩ :=
    consecutive_of_weight_budget (activeBases X v) (tupleWidth (h X)) D coeff
      (h X) hinj (tuple_le_width (h X)) hbudget
  have hnrange : n ∈ Finset.Ioc X (2 * X) := (Finset.mem_filter.mp hn).1
  have hij : i < j := by
    have haij : a i < a j := (Nat.mul_lt_mul_right (twoDilate_pos b X)).mp hlt
    exact (hmono.lt_iff_lt).1 haij
  refine ⟨i, j, hij, n, (Finset.mem_Ioc.mp hnrange).1.le, (Finset.mem_Ioc.mp hnrange).2,
    ?_, ?_, ?_, ?_⟩
  · exact hlt
  · exact hp
  · exact hq
  · exact hvoid

/-- Conditional exact-gap interval from one restricted weighted outsider
estimate.  This theorem makes the analytic obligation and strict numerical
budget explicit; the required instance is established in later modules. -/
theorem initial_subsequences_of_sparse_weighted_outsiders {η B : ℝ}
    (hη : 0 < η) (hmargin : B * η < pairFraction)
    (hout : SparseWeightedOutsiders η B) :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 C) :=
  initial_subsequences_of_sparse_grid hη (sparse_consecutive_of_weighted_outsiders hmargin hout)

#print axioms eventually_sparse_pair_weight_lower
#print axioms sparse_consecutive_of_weighted_outsiders
#print axioms initial_subsequences_of_sparse_weighted_outsiders

end Maynard.WeightedPintz

import Submission.Maynard.GeneralConsecutive
import Submission.Maynard.UniformConsecutive

/-!
# Uniform short consecutive tuples for any detector

The family-by-family weighted deletion theorem can be uniformized over all
admissible injective wheel-separated tuples at each sufficiently large scale.
A fixed factorial tuple supplies the required fallback in the diagonal-choice
argument.  The small-window and wheel-separation hypotheses remain explicit.
-/

open Filter Finset Real
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.GeneralUniform

open Maynard.GeneralConsecutive Maynard.UniformConsecutive Maynard.OutsideMainBound
open Maynard.WeightedPintz Maynard.GrowingWheel Maynard.BoundedGaps
open Maynard.SeparatedLocal Maynard.SimplexScale Maynard.PiecewiseTest GPY.SelbergBridge

/-- The factorial tuple is a uniformly valid fallback in any positive
logarithmic window, in every finite dimension. -/
theorem eventually_factorial_fallback {k : ℕ} (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop,
      SeparatesDifferences (factorialTuple k) (wheel X) ∧
      Function.Injective (factorialTuple k) ∧
      Admissible (Finset.univ.image (factorialTuple k)) ∧
      (tupleWidth (factorialTuple k) : ℝ) ≤ η * Real.log (X : ℝ) := by
  let H := Nat.factorial k * (k - 1)
  have hbound : ∀ i : Fin k, factorialTuple k i ≤ H := factorialTuple_le k
  have hw : tupleWidth (factorialTuple k) ≤ H :=
    Finset.sup_le (fun i hi => hbound i)
  have hsep := eventually_separates_fixed (factorialTuple k)
    (factorialTuple_injective k) hbound
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsep, hlog.eventually_ge_atTop ((H : ℝ) / η)] with X hs hl
  refine ⟨hs, factorialTuple_injective k, factorialTuple_admissible k, ?_⟩
  have hwR : (tupleWidth (factorialTuple k) : ℝ) ≤ H := by exact_mod_cast hw
  have hlogbound : (H : ℝ) ≤ η * Real.log (X : ℝ) := by
    have hh := (div_le_iff₀ hη).mp hl
    simpa only [mul_comm] using hh
  exact hwR.trans hlogbound

/-- Uniformly over every admissible injective short separated tuple at each
sufficiently large scale, some pair of entries is globally consecutive. -/
theorem eventually_uniform_short_separated_of_score {m : ℕ} (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex (m + 1))
    (hscore : unitMass (m + 1) F < ((1 / 4 : ℝ) - δ) *
      ∑ i : Fin (m + 1), unitSliceJ m F i)
    (η : ℝ) (hη : 0 < η)
    (hmargin : outsideMainConstant (m + 1) * η <
      Maynard.GeneralWeightedSupply.pairFraction δ F) :
    ∀ᶠ X : ℕ in atTop, ∀ a : Fin (m + 1) → ℕ,
      SeparatesDifferences a (wheel X) → Function.Injective a →
      Admissible (Finset.univ.image a) →
      (tupleWidth a : ℝ) ≤ η * Real.log (X : ℝ) →
      ∃ n ∈ Finset.Ioc X (2 * X), ∃ i j : Fin (m + 1), a i < a j ∧
        (n + a i).Prime ∧ (n + a j).Prime ∧
        ∀ r : ℕ, n + a i < r → r < n + a j → ¬ r.Prime := by
  let P : ℕ → (Fin (m + 1) → ℕ) → Prop := fun X a =>
    SeparatesDifferences a (wheel X) ∧ Function.Injective a ∧
      Admissible (Finset.univ.image a) ∧
      (tupleWidth a : ℝ) ≤ η * Real.log (X : ℝ)
  let Q : ℕ → (Fin (m + 1) → ℕ) → Prop := fun X a =>
    ∃ n ∈ Finset.Ioc X (2 * X), ∃ i j : Fin (m + 1), a i < a j ∧
      (n + a i).Prime ∧ (n + a j).Prime ∧
      ∀ r : ℕ, n + a i < r → r < n + a j → ¬ r.Prime
  have hd : ∀ᶠ X : ℕ in atTop, P X (factorialTuple (m + 1)) :=
    eventually_factorial_fallback η hη
  have hmoving (f : ℕ → Fin (m + 1) → ℕ) (hf : ∀ᶠ X : ℕ in atTop, P X (f X)) :
      ∀ᶠ X : ℕ in atTop, Q X (f X) := by
    have hs := hf.mono (fun X hX => hX.1)
    have hi := hf.mono (fun X hX => hX.2.1)
    have ha := hf.mono (fun X hX => hX.2.2.1)
    have hw := hf.mono (fun X hX => hX.2.2.2)
    have hh := eventually_consecutive_of_score δ hδ0 hδ F hF hsupp hscore η hη hmargin
      f hs hi ha hw
    filter_upwards [hh] with X hX
    obtain ⟨n, hn, hres, i, j, hij, hp, hq, hvoid⟩ := hX
    exact ⟨n, hn, i, j, hij, hp, hq, hvoid⟩
  have huniform := eventually_forall_of_moving_families P Q
    (fun _ => factorialTuple (m + 1)) hd hmoving
  filter_upwards [huniform] with X hX a hs hi ha hw
  exact hX a ⟨hs, hi, ha, hw⟩

#print axioms eventually_factorial_fallback
#print axioms eventually_uniform_short_separated_of_score

end Maynard.GeneralUniform

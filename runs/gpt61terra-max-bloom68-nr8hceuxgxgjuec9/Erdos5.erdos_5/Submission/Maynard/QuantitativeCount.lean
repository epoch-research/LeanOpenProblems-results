import Submission.Maynard.QuantitativeSupply
import Submission.Maynard.SampledWeightMoment

/-!
# From retained sieve weight to a quantitative tuple count

Cauchy--Schwarz, the verified positive clean weight, and the elementary
second-moment bound yield a lower bound `c X / (1+log(3X))^K` for translations
with globally consecutive prime tuple entries.  The dimension-dependent
exponent is very large and the constant is qualitative.  The moving tuple
must satisfy the same short-window, admissibility, injectivity, and explicit
wheel-separation hypotheses as the underlying sieve theorem.
-/

open Filter Finset Real
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.QuantitativeCount

open Maynard.MultiSieve Maynard.CoefficientSupport Maynard.GrowingWheel
open Maynard.SeparatedLocal Maynard.MovingDetector Maynard.WeightedSupply Maynard.WeightedPintz
open Maynard.OutsideMainBound Maynard.PresieveMassLimit Maynard.SimplexScale
open Maynard.PiecewiseTest Maynard.GeneralConsecutive Maynard.QuantitativeRemoval
open Maynard.QuantitativeSupply Maynard.SampledWeightMoment Maynard.SampledRemainders
open GPY.Bridge GPY.ScaleBounds GPY.SelbergBridge

/-- The explicit, deliberately coarse logarithmic exponent. -/
def countExponent (k : ℕ) : ℕ :=
  (k + 1) * 2 + (20 * k + 2 ^ (4 * k))

/-- Finite Cauchy--Schwarz turns a weighted lower bound and a square-weight
upper bound into a lower bound involving the cardinality of a larger set. -/
theorem finite_count_cauchy {α : Type*} (S T : Finset α) (hsub : S ⊆ T)
    (w : α → ℝ) (A B : ℝ) (hA : 0 ≤ A)
    (hfirst : A ≤ ∑ x ∈ S, w x)
    (hsecond : (∑ x ∈ T, w x ^ 2) ≤ B) (hB : 0 ≤ B) :
    A ^ 2 ≤ (T.card : ℝ) * B := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) w
  have hcs' : (∑ x ∈ S, w x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, w x ^ 2 := by
    simpa using hcs
  have hS : (∑ x ∈ S, w x ^ 2) ≤ ∑ x ∈ T, w x ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro x hx hnot
    positivity
  have hc : (S.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  calc
    _ ≤ (∑ x ∈ S, w x) ^ 2 := pow_le_pow_left₀ hA hfirst _
    _ ≤ (S.card : ℝ) * ∑ x ∈ S, w x ^ 2 := hcs'
    _ ≤ (S.card : ℝ) * B :=
      mul_le_mul_of_nonneg_left (hS.trans hsecond) (Nat.cast_nonneg _)
    _ ≤ (T.card : ℝ) * B := mul_le_mul_of_nonneg_right hc hB

/-- Elementary algebra for the quantitative Cauchy--Schwarz conclusion. -/
theorem lower_of_cauchy {ε X Q H K N : ℝ}
    (_hε : 0 < ε) (hX : 0 < X) (hQ : 0 < Q) (hH : 0 < H) (hK : 0 < K)
    (hcs : (ε * X / Q) ^ 2 ≤ N * (K * X * H)) :
    (ε ^ 2 / K) * X / (Q ^ 2 * H) ≤ N := by
  have hQ2 : 0 < Q ^ 2 := pow_pos hQ _
  have hden : 0 < K * Q ^ 2 * H := by positivity
  have hc1 : (ε * X) ^ 2 / Q ^ 2 ≤ N * (K * X * H) := by
    simpa only [div_pow] using hcs
  have hc2 := (div_le_iff₀ hQ2).mp hc1
  have hmul : (ε ^ 2 * X) * X ≤ (N * (K * Q ^ 2 * H)) * X := by
    calc
      _ = (ε * X) ^ 2 := by ring
      _ ≤ (N * (K * X * H)) * Q ^ 2 := hc2
      _ = _ := by ring
  have hnum : ε ^ 2 * X ≤ N * (K * Q ^ 2 * H) :=
    (mul_le_mul_iff_of_pos_right hX).mp hmul
  have hdiv : (ε ^ 2 * X) / (K * Q ^ 2 * H) ≤ N := (div_le_iff₀ hden).2 hnum
  convert hdiv using 1; ring

/-- The quantitative count for an admissible short wheel-separated moving
tuple and an arbitrary certified detector. -/
theorem eventually_consecutive_count_of_score {m : ℕ} (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex (m + 1))
    (hscore : unitMass (m + 1) F < ((1 / 4 : ℝ) - δ) *
      ∑ i : Fin (m + 1), unitSliceJ m F i)
    (η : ℝ) (hη : 0 < η)
    (hmargin : outsideMainConstant (m + 1) * η <
      Maynard.GeneralWeightedSupply.pairFraction δ F)
    (h : ℕ → Fin (m + 1) → ℕ)
    (hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X))
    (hinj : ∀ᶠ X : ℕ in atTop, Function.Injective (h X))
    (hadm : ∀ᶠ X : ℕ in atTop, Admissible (Finset.univ.image (h X)))
    (hwidth : ∀ᶠ X : ℕ in atTop,
      (tupleWidth (h X) : ℝ) ≤ η * Real.log (X : ℝ)) :
    ∀ᶠ X : ℕ in atTop,
      (cleanFraction δ F η ^ 2 / (3 * ((m + 1 : ℕ) : ℝ))) *
          (X : ℝ) / logScale (3 * X) ^ countExponent (m + 1) ≤
        ((consecutiveBases (Finset.Ioc X (2 * X)) (h X)).card : ℝ) := by
  let k := m + 1
  let ε := cleanFraction δ F η
  have hk : 0 < k := by dsimp [k]; omega
  have hε : 0 < ε := cleanFraction_pos hmargin
  have hclean := eventually_consecutiveWeight_lower_of_score δ hδ0 hδ F hF hsupp hscore
    η hη hmargin h hsep hinj hadm hwidth
  have ⟨hwidthX, _⟩ := eventually_short_width_bounds h η hη hwidth
  have hshift : ∀ᶠ X : ℕ in atTop, ∀ i, h X i ≤ X := by
    filter_upwards [hwidthX] with X hw i
    exact (tuple_le_width (h X) i).trans hw
  filter_upwards [hclean, hshift, eventually_ge_atTop 2] with X hc hshiftX hX
  let v := movingResidue h X
  let D := validVectors k (level δ X) (wheel X)
  let coeff := sampledCoefficient (level δ X) (wheel X) F
  let w : ℕ → ℝ := sieveWeight D coeff (h X)
  let S := consecutiveBases (activeBases X v) (h X)
  let T := consecutiveBases (Finset.Ioc X (2 * X)) (h X)
  let L := logScale X
  let M := logScale (3 * X)
  let Q := M ^ (k + 1)
  let H := M ^ (20 * k + 2 ^ (4 * k))
  let K : ℝ := 3 * (k : ℝ)
  have hXr : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hL : 0 < L := by dsimp [L]; have := logScale_ge_one X; linarith
  have hLM : L ≤ M := by apply logScale_mono_nat; omega
  have hM : 0 < M := hL.trans_le hLM
  have hQ : 0 < Q := pow_pos hM _
  have hH : 0 < H := pow_pos hM _
  have hK : 0 < K := by dsimp [K]; exact mul_pos (by norm_num) (by exact_mod_cast hk)
  have hpow : L ^ (k + 1) ≤ M ^ (k + 1) := pow_le_pow_left₀ hL.le hLM _
  have hmass : (X : ℝ) / Q ≤ massScale δ k X := by
    have hdiv : (X : ℝ) / Q ≤ (X : ℝ) / L ^ (k + 1) :=
      div_le_div_of_nonneg_left hXr.le (pow_pos hL _) hpow
    exact hdiv.trans (massScale_ge_div_log δ k X (by omega))
  have hfirst : ε * (X : ℝ) / Q ≤ ∑ n ∈ S, w n := by
    have hh := mul_le_mul_of_nonneg_left hmass hε.le
    change ε * massScale δ k X < ∑ n ∈ S, w n at hc
    calc
      _ = ε * ((X : ℝ) / Q) := by ring
      _ ≤ ε * massScale δ k X := hh
      _ ≤ _ := hc.le
  have hsub : S ⊆ T := by
    intro n hn
    have hn' : n ∈ activeBases X v ∧ HasConsecutiveEntry (h X) n := by
      simpa only [S, consecutiveBases, Finset.mem_filter] using hn
    have hnA : n ∈ Finset.Ioc X (2 * X) := (Finset.mem_filter.mp hn'.1).1
    simpa only [T, consecutiveBases, Finset.mem_filter] using ⟨hnA, hn'.2⟩
  have hTsub : T ⊆ Finset.Ioc X (2 * X) := by
    intro n hn
    have hn' : n ∈ Finset.Ioc X (2 * X) ∧ HasConsecutiveEntry (h X) n := by
      simpa only [T, consecutiveBases, Finset.mem_filter] using hn
    exact hn'.1
  have hmoment := sampledWeight_second_moment (W := wheel X) hk (by omega : 1 ≤ X)
    (level_le_scale hδ0.le (by omega : 1 ≤ X)) F hF (h X) hshiftX
  have hsecond : (∑ n ∈ T, w n ^ 2) ≤ K * (X : ℝ) * H := by
    have hsubsum : (∑ n ∈ T, w n ^ 2) ≤
        ∑ n ∈ Finset.Ioc X (2 * X), w n ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hTsub
      intro n hn hnot
      positivity
    exact hsubsum.trans hmoment
  have hB : 0 ≤ K * (X : ℝ) * H := by positivity
  have hA : 0 ≤ ε * (X : ℝ) / Q := by positivity
  have hcs := finite_count_cauchy S T hsub w (ε * (X : ℝ) / Q)
    (K * (X : ℝ) * H) hA hfirst hsecond hB
  have hcount := lower_of_cauchy hε hXr hQ hH hK hcs
  have hden : Q ^ 2 * H = M ^ countExponent k := by
    dsimp [Q, H, countExponent]
    rw [← pow_mul, ← pow_add]
  change (ε ^ 2 / K) * (X : ℝ) / M ^ countExponent k ≤ (T.card : ℝ)
  rw [← hden]
  exact hcount

#print axioms finite_count_cauchy
#print axioms lower_of_cauchy
#print axioms eventually_consecutive_count_of_score

end Maynard.QuantitativeCount

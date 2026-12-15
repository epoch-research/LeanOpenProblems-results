import Submission.Maynard.OutsideAverageLimit
import Submission.Maynard.OutsiderScalarLimit
import Submission.Maynard.OutsiderDistance
import Submission.Maynard.OutsiderReduction

/-!
# Averaged outside-prime local main term

Combining the unconditional pointwise local-form bound with the reduced-wheel
average gives a uniform upper bound for the sum of outside-prime local main
terms of any separated tuple in a short logarithmic window.  This module
contains no unproved distribution or singular-series hypothesis.
-/

open Filter Finset Real
open scoped BigOperators Topology

namespace Maynard.OutsideMainBound

open Maynard.CoefficientSupport Maynard.GrowingWheel Maynard.CollisionBudget
open Maynard.OutsiderLocal Maynard.OutsiderBV Maynard.OutsiderTransformBound
open Maynard.OutsiderScalarLimit Maynard.OutsiderDistance Maynard.OutsideAverage
open Maynard.OutsideAverageLimit Maynard.OutsiderReduction Maynard.WeightedPintz
open Maynard.PresieveMassLimit Maynard.SeparatedLocal
open GPY.Bridge GPY.ScaleBounds GPY.SingularCollision

/-- A finite dimension-only constant for the outside-prime main term. -/
noncomputable def outsideMainConstant (k : ℕ) : ℝ :=
  3 * ((k : ℝ) + 1) * outsideLocalConstant k

theorem outsideMainConstant_nonneg (k : ℕ) : 0 ≤ outsideMainConstant k := by
  unfold outsideMainConstant
  exact mul_nonneg (by positivity) (outsideLocalConstant_nonneg k)

/-- Uniform averaged outside main term for the actual sampled coefficient.
The tuple may depend on `X`, but it must be wheel-separated. -/
theorem eventually_sum_outsiderMain_le {k : ℕ} (δ η : ℝ)
    (hδ : δ < 1 / 4) (hη : 0 < η)
    (F : (Fin k → ℝ) → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ (v : ℕ) (h : Fin k → ℕ),
      SeparatesDifferences h (wheel X) →
      (tupleWidth h : ℝ) ≤ η * Real.log (X : ℝ) →
      (∑ s ∈ outsideShifts h,
        outsiderMain X (wheel X) v (validVectors k (level δ X) (wheel X))
          (sampledCoefficient (level δ X) (wheel X) F) h s) ≤
        outsideMainConstant k * η * massScale δ k X * Real.log (X : ℝ) := by
  classical
  have hlocal := eventually_outsiderLocalForm_le (k := k) δ hδ
  have haverage := eventually_sum_gapProduct_sq_le (k := k) η hη
  filter_upwards [hlocal, haverage] with X hlocalX havgX v h hsep hwidth
  let W := wheel X
  let D := wheelDepth X
  let R := level δ X
  let V := validVectors k R W
  let coeff := sampledCoefficient R W F
  let H := tupleWidth h + 1
  let S := outsideShifts h
  let J := reducedShifts H W v
  let ρ : ℝ := (W.totient : ℝ) / (W : ℝ)
  let φ : ℝ := W.totient
  let L := logScale R
  let T := Real.log (X : ℝ)
  let Q : ℝ := outsideLocalConstant k * (ρ * L) ^ k
  let B : ℝ := ((X : ℝ) / φ) * Q
  let G : ℕ → ℝ := fun s =>
    (∏ i, gapWeight 2 (D + 1) (Nat.dist s (h i))) ^ 2
  have hW : 0 < W := (wheel_properties X).1
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hφ : (0 : ℝ) < φ := by
    dsimp [φ]
    exact_mod_cast (Nat.totient_pos.mpr hW)
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hL : 0 ≤ L := by dsimp [L]; have := logScale_ge_one R; linarith
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact mul_nonneg (outsideLocalConstant_nonneg k) (pow_nonneg (mul_nonneg hρ hL) _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hG (s : ℕ) : 0 ≤ G s := sq_nonneg _
  have hpos : ∀ d ∈ V, ∀ i, 0 < d i := fun d hd => (mem_validVectors_iff.mp hd).1
  have hcop : ∀ d ∈ V, Nat.Coprime W (∏ i, d i) :=
    fun d hd => (mem_validVectors_iff.mp hd).2.2.2
  have hWsmall : ContainsSmallPrimes W D := primorial_contains_small_primes D
  have hh : ∀ i, h i < H := fun i => by
    have := tuple_le_width h i
    dsimp [H]
    omega
  have hH : (H : ℝ) ≤ η * T + 1 := by
    dsimp [H, T]
    push_cast
    linarith
  have hpoint (s : ℕ) (hs : s ∈ S) :
      outsiderMain X W v V coeff h s ≤
        if Nat.Coprime (v + s) W then B * G s else 0 := by
    have hsnot : s ∉ Finset.univ.image h := (Finset.mem_sdiff.mp hs).2
    have houtside : ∀ i, s ≠ h i := by
      intro i heq
      apply hsnot
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩
    have hdist := distanceBudget_le_gapProduct (R := R) h s houtside hWsmall
    have hdist0 := distanceBudget_nonneg W R h s
    have hdistSq : distanceBudget W R h s ^ 2 ≤ G s := by
      dsimp [G]
      exact pow_le_pow_left₀ hdist0 hdist 2
    have hlocal' : outsiderLocalForm V coeff h s ≤ Q * G s := by
      have hraw := hlocalX V (sampledY R F) (Subset.rfl)
        (fun r hr => sampledY_abs_le_one F hF r) h s
      change outsiderLocalForm V coeff h s ≤ Q * distanceBudget W R h s ^ 2 at hraw
      exact hraw.trans (mul_le_mul_of_nonneg_left hdistSq hQ)
    rw [outsiderMain_eq_form hW X v V coeff h s hpos hcop hsep]
    by_cases hred : Nat.Coprime (v + s) W
    · simp only [if_pos hred]
      have hm := mul_le_mul_of_nonneg_left hlocal' (div_nonneg (Nat.cast_nonneg X) hφ.le)
      change (X : ℝ) / φ * outsiderLocalForm V coeff h s ≤ B * G s
      calc
        _ ≤ (X : ℝ) / φ * (Q * G s) := hm
        _ = _ := by dsimp [B]; ring
    · simp [hred]
  have hsub : S.filter (fun s => Nat.Coprime (v + s) W) ⊆ J := by
    intro s hs
    have hs' : s ∈ S ∧ Nat.Coprime (v + s) W := by
      simpa only [Finset.mem_filter] using hs
    have hsr : s ∈ Finset.range H := (Finset.mem_sdiff.mp hs'.1).1
    simpa only [J, reducedShifts, Finset.mem_filter] using ⟨hsr, hs'.2⟩
  have hsum : (∑ s ∈ S, if Nat.Coprime (v + s) W then B * G s else 0) =
      B * ∑ s ∈ S.filter (fun s => Nat.Coprime (v + s) W), G s := by
    rw [Finset.mul_sum, Finset.sum_filter]
  have hsubset := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s hs hn => hG s)
  have havg := havgX H v h hH hh
  change (∑ s ∈ J, G s) ≤ 3 * ((k : ℝ) + 1) * ρ * η * T at havg
  have heq : B * (3 * ((k : ℝ) + 1) * ρ * η * T) =
      outsideMainConstant k * η * massScale δ k X * T := by
    have hφne : ((wheel X).totient : ℝ) ≠ 0 := by
      simpa only [φ, W] using (ne_of_gt hφ)
    have hWne : (wheel X : ℝ) ≠ 0 := by
      simpa only [W] using (ne_of_gt hWr)
    dsimp [B, Q, ρ, φ, L, W, R, outsideMainConstant, massScale]
    rw [mul_pow]
    field_simp [hφne, hWne]
    <;> ring
  calc
    _ ≤ ∑ s ∈ S, if Nat.Coprime (v + s) W then B * G s else 0 :=
      Finset.sum_le_sum hpoint
    _ = B * ∑ s ∈ S.filter (fun s => Nat.Coprime (v + s) W), G s := hsum
    _ ≤ B * ∑ s ∈ J, G s := mul_le_mul_of_nonneg_left hsubset hB
    _ ≤ B * (3 * ((k : ℝ) + 1) * ρ * η * T) :=
      mul_le_mul_of_nonneg_left havg hB
    _ = _ := heq

#print axioms outsideMainConstant_nonneg
#print axioms eventually_sum_outsiderMain_le

end Maynard.OutsideMainBound

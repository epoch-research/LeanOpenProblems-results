import Submission.Maynard.OutsiderDiagonal
import Submission.Maynard.CollisionTail

/-!
# Directed-edge expansion for the outside-prime form

The exact outside local form can be expanded into the positive diagonal and
an explicit signed sum over directed cross-coordinate collision divisors.
Unlike the ordinary prime-coordinate expansion, no tuple coordinate is
forced to be one: the prime is at the additional outside shift.  This file
is purely finite algebra and does not bound the signed tail.
-/

open Finset
open scoped BigOperators

namespace Maynard.OutsiderEdges

open Maynard.MultiSieve Maynard.CoefficientSupport Maynard.IdealDiagonal
open Maynard.PrimeKernel Maynard.SeparatedLocal Maynard.OutsiderLocal
open Maynard.OutsiderDiagonal Maynard.PrimeCollisionExpansion
open Maynard.CollisionKernel Maynard.CollisionCoordinates Maynard.CollisionTail
open GPY.DivisorHarmonic

/-- The outside-prime divisor transform after the distance truncation. -/
noncomputable def outsideInner {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ) (u : Fin k → ℕ) : ℝ :=
  ∑ d ∈ D, distanceTruncate h s coeff d * primeIncidence u d

theorem outsideInner_eq_sum {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ) (u : Fin k → ℕ) :
    outsideInner D coeff h s u =
      ∑ d ∈ D, if VectorDvd u d ∧ DistanceAllowed h s d then coeff d / vectorPhi d else 0 := by
  unfold outsideInner
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hdu : VectorDvd u d <;> by_cases hallow : DistanceAllowed h s d <;>
    simp [distanceTruncate, primeIncidence, hdu, hallow, div_eq_mul_inv]

/-- The original local form has the standard pairwise-restricted totient
kernel after truncating both coefficients. -/
theorem outsiderLocalForm_eq_restricted {k : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ) :
    outsiderLocalForm D coeff h s = ∑ d ∈ D, ∑ e ∈ D,
      if PairwiseCoordinates d e then
        distanceTruncate h s coeff d * distanceTruncate h s coeff e /
          ∏ i, ((coordLcm d e i).totient : ℝ) else 0 := by
  classical
  unfold outsiderLocalForm
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  by_cases hp : PairwiseCoordinates d e
  · have hφ : (commonModulus d e).totient =
        ∏ i, (coordLcm d e i).totient := by
      rw [commonModulus_eq_prod d e hp]
      exact totient_prod_pairwise _ _ (fun a ha b hb hab => hp a b hab)
    rw [hφ, Nat.cast_prod]
    simp only [distance_allowed_lcm_iff]
    by_cases hd' : DistanceAllowed h s d <;> by_cases he' : DistanceAllowed h s e <;>
      simp [hp, hd', he', distanceTruncate]
  · simp [hp]

/-- One pair of coefficients has the exact prime-kernel and directed-edge
expansion. -/
theorem outside_summand_eq_edge_expansion {k R : ℕ} (d e : Fin k → ℕ)
    (cd ce : ℝ) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hdR : ∀ i, d i ≤ R)
    (hdsq : Squarefree (∏ i, d i)) (hesq : Squarefree (∏ i, e i)) :
    (if PairwiseCoordinates d e then
      cd * ce / ∏ i, ((coordLcm d e i).totient : ℝ) else 0) =
      ∑ u ∈ boxTuples k R, ∑ z ∈ edgeBox k R,
        vectorG u * edgeMu z * (cd * primeIncidence (leftRequired u z) d) *
          (ce * primeIncidence (rightRequired u z) e) := by
  classical
  have hk := reciprocal_totient_lcm_product_eq_kernel hd he hdR hdsq
  have hc := pairwise_indicator_eq_edge_sum d e hd he hdR hdsq hesq
  calc
    _ = cd * ce * ((1 : ℝ) / ∏ i, ((coordLcm d e i).totient : ℝ)) *
        (if PairwiseCoordinates d e then (1 : ℝ) else 0) := by
      by_cases hp : PairwiseCoordinates d e <;> simp [hp] <;> ring
    _ = cd * ce *
        (∑ u ∈ boxTuples k R, vectorG u * primeIncidence u d * primeIncidence u e) *
        (∑ z ∈ edgeBox k R, if EdgeDivides z d e then edgeMu z else 0) := by rw [hk, hc]
    _ = ∑ u ∈ boxTuples k R, ∑ z ∈ edgeBox k R,
        cd * ce * ((vectorG u * primeIncidence u d * primeIncidence u e) *
          (if EdgeDivides z d e then edgeMu z else 0)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro z hz
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro z hz
      rw [prime_incidence_edge_factor]
      ring

/-- Exact directed-edge expansion of the outside local form. -/
theorem outsiderLocalForm_eq_edge_expansion {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hbound : ∀ d ∈ D, ∀ i, d i ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i)) :
    outsiderLocalForm D coeff h s =
      ∑ u ∈ boxTuples k R, ∑ z ∈ edgeBox k R,
        vectorG u * edgeMu z * outsideInner D coeff h s (leftRequired u z) *
          outsideInner D coeff h s (rightRequired u z) := by
  classical
  calc
    outsiderLocalForm D coeff h s = ∑ d ∈ D, ∑ e ∈ D,
        ∑ u ∈ boxTuples k R, ∑ z ∈ edgeBox k R,
          vectorG u * edgeMu z *
            (distanceTruncate h s coeff d * primeIncidence (leftRequired u z) d) *
            (distanceTruncate h s coeff e * primeIncidence (rightRequired u z) e) := by
      rw [outsiderLocalForm_eq_restricted]
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      exact outside_summand_eq_edge_expansion d e _ _
        (hpos d hd) (hpos e he) (hbound d hd) (hsq d hd) (hsq e he)
    _ = ∑ u ∈ boxTuples k R, ∑ z ∈ edgeBox k R,
        vectorG u * edgeMu z *
          (∑ d ∈ D, distanceTruncate h s coeff d * primeIncidence (leftRequired u z) d) *
          (∑ e ∈ D, distanceTruncate h s coeff e * primeIncidence (rightRequired u z) e) :=
      bilinear_rearrange D (boxTuples k R) (edgeBox k R)
        (fun u z => vectorG u * edgeMu z)
        (fun u z d => distanceTruncate h s coeff d * primeIncidence (leftRequired u z) d)
        (fun u z e => distanceTruncate h s coeff e * primeIncidence (rightRequired u z) e)
    _ = _ := rfl

/-- The sum over nontrivial directed collision vectors. -/
noncomputable def outsideEdgeTail {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ) : ℝ :=
  ∑ u ∈ boxTuples k R, ∑ z ∈ (edgeBox k R).erase trivialEdges,
    vectorG u * edgeMu z * outsideInner D coeff h s (leftRequired u z) *
      outsideInner D coeff h s (rightRequired u z)

/-- The true outside form is its positive square diagonal plus the
nontrivial signed directed-edge tail. -/
theorem outsiderLocalForm_eq_diagonal_add_edgeTail {k R : ℕ} (hR : 1 ≤ R)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hbound : ∀ d ∈ D, ∀ i, d i ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i)) :
    outsiderLocalForm D coeff h s =
      (∑ u ∈ boxTuples k R, vectorG u * (outsideInner D coeff h s u) ^ 2) +
        outsideEdgeTail (R := R) D coeff h s := by
  classical
  rw [outsiderLocalForm_eq_edge_expansion D coeff h s hpos hbound hsq]
  unfold outsideEdgeTail
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  have htriv : trivialEdges ∈ edgeBox k R := trivialEdges_mem_box hR
  have hsplit := Finset.add_sum_erase (edgeBox k R)
    (fun z => vectorG u * edgeMu z * outsideInner D coeff h s (leftRequired u z) *
      outsideInner D coeff h s (rightRequired u z)) htriv
  have hterm : vectorG u * edgeMu (trivialEdges (k := k)) *
      outsideInner D coeff h s (leftRequired u trivialEdges) *
      outsideInner D coeff h s (rightRequired u trivialEdges) =
        vectorG u * (outsideInner D coeff h s u) ^ 2 := by
    rw [(required_trivial u).1, (required_trivial u).2, edgeMu_trivial]
    ring
  rw [← hsplit, hterm]

#print axioms outsideInner_eq_sum
#print axioms outsiderLocalForm_eq_restricted
#print axioms outside_summand_eq_edge_expansion
#print axioms outsiderLocalForm_eq_edge_expansion
#print axioms outsiderLocalForm_eq_diagonal_add_edgeTail

end Maynard.OutsiderEdges

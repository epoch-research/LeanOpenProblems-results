import Submission.Maynard.CollisionCoordinates
import Submission.Maynard.DualDiagonal

/-!
# Exact multidimensional collision expansion for the mass form

The separated mass lcm form is expanded using one Möbius divisor for every
directed cross-coordinate pair.  The coefficient variables separate into
two independent Selberg transforms, one for the lcm of the outgoing edge
divisors and one for the incoming ones.  The result is an exact finite
identity, including all nontrivial collision terms.  No tail estimate is
claimed in this module.
-/

open Finset
open scoped BigOperators

namespace Maynard.CollisionExpansion

open Maynard.MultiSieve Maynard.CoefficientSupport Maynard.SeparatedLocal
open Maynard.SeparatedForms Maynard.IdealDiagonal Maynard.DualDiagonal
open Maynard.CollisionKernel Maynard.CollisionCoordinates GPY.DivisorHarmonic

/-- The diagonal and edge divisibility indicators separate exactly after
forming the two required lcm vectors. -/
theorem incidence_edge_factor {k : ℕ} (u d e : Fin k → ℕ) (s : Edge k → ℕ) :
    (vectorPhi u * incidence u d * incidence u e) *
      (if EdgeDivides s d e then edgeMu s else 0) =
    vectorPhi u * edgeMu s * incidence (leftRequired u s) d * incidence (rightRequired u s) e := by
  classical
  have hiff := required_dvd_iff u d e s
  by_cases hd : VectorDvd u d <;> by_cases he : VectorDvd u e <;>
    by_cases hs : EdgeDivides s d e <;> by_cases hl : VectorDvd (leftRequired u s) d <;>
      by_cases hr : VectorDvd (rightRequired u s) e <;>
        simp_all [incidence] <;> ring

/-- The Selberg transform before multiplication by the Möbius and totient
factors. -/
noncomputable def massInner {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (u : Fin k → ℕ) : ℝ :=
  ∑ d ∈ D, coeff d * incidence u d

/-- Expand one summand of the true mass form into diagonal and directed
collision divisors. -/
theorem mass_summand_eq_edge_expansion {k R : ℕ} (d e : Fin k → ℕ)
    (cd ce : ℝ) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hdR : ∀ i, d i ≤ R)
    (hdsq : Squarefree (∏ i, d i)) (hesq : Squarefree (∏ i, e i)) :
    (if PairwiseCoordinates d e then
      cd * ce / ∏ i, (coordLcm d e i : ℝ) else 0) =
      ∑ u ∈ boxTuples k R, ∑ s ∈ edgeBox k R,
        vectorPhi u * edgeMu s * (cd * incidence (leftRequired u s) d) *
          (ce * incidence (rightRequired u s) e) := by
  classical
  have hk := reciprocal_lcm_product_eq_kernel hd he hdR
  have hc := pairwise_indicator_eq_edge_sum d e hd he hdR hdsq hesq
  calc
    _ = cd * ce * ((1 : ℝ) / ∏ i, (coordLcm d e i : ℝ)) *
        (if PairwiseCoordinates d e then (1 : ℝ) else 0) := by
      by_cases hp : PairwiseCoordinates d e <;> simp [hp] <;> ring
    _ = cd * ce *
        (∑ u ∈ boxTuples k R, vectorPhi u * incidence u d * incidence u e) *
        (∑ s ∈ edgeBox k R, if EdgeDivides s d e then edgeMu s else 0) := by rw [hk, hc]
    _ = ∑ u ∈ boxTuples k R, ∑ s ∈ edgeBox k R,
        cd * ce * ((vectorPhi u * incidence u d * incidence u e) *
          (if EdgeDivides s d e then edgeMu s else 0)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro s hs
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro s hs
      rw [incidence_edge_factor]
      ring

/-- Exact directed-edge expansion of the separated mass form. -/
theorem massForm_eq_edge_expansion {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hbound : ∀ d ∈ D, ∀ i, d i ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i)) :
    massForm D coeff =
      ∑ u ∈ boxTuples k R, ∑ s ∈ edgeBox k R,
        vectorPhi u * edgeMu s * massInner D coeff (leftRequired u s) *
          massInner D coeff (rightRequired u s) := by
  classical
  calc
    massForm D coeff = ∑ d ∈ D, ∑ e ∈ D,
        ∑ u ∈ boxTuples k R, ∑ s ∈ edgeBox k R,
          vectorPhi u * edgeMu s * (coeff d * incidence (leftRequired u s) d) *
            (coeff e * incidence (rightRequired u s) e) := by
      unfold massForm
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      exact mass_summand_eq_edge_expansion d e (coeff d) (coeff e)
        (hpos d hd) (hpos e he) (hbound d hd) (hsq d hd) (hsq e he)
    _ = ∑ u ∈ boxTuples k R, ∑ s ∈ edgeBox k R,
        vectorPhi u * edgeMu s *
          (∑ d ∈ D, coeff d * incidence (leftRequired u s) d) *
          (∑ e ∈ D, coeff e * incidence (rightRequired u s) e) :=
      bilinear_rearrange D (boxTuples k R) (edgeBox k R)
        (fun u s => vectorPhi u * edgeMu s)
        (fun u s d => coeff d * incidence (leftRequired u s) d)
        (fun u s e => coeff e * incidence (rightRequired u s) e)
    _ = _ := rfl

/-- The normalized inner transform, in its divisor-incidence form. -/
theorem massInner_eq_sum {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (u : Fin k → ℕ) :
    massInner D coeff u =
      ∑ d ∈ D, if VectorDvd u d then coeff d / vectorDen d else 0 := by
  unfold massInner
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : VectorDvd u d <;> simp [incidence, h, div_eq_mul_inv]

/-- On product-squarefree support the unnormalized transform is exactly
`μ(u)y(u)/φ(u)`, with the zero case handled without an extra hypothesis. -/
theorem massInner_eq_dualY {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (u : Fin k → ℕ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i)) :
    massInner D coeff u = vectorMu u / vectorPhi u * dualY D coeff u := by
  rw [massInner_eq_sum]
  by_cases hm : ∃ d ∈ D, VectorDvd u d
  · obtain ⟨d, hd, hud⟩ := hm
    have hmu := vectorMu_sq_eq_one_of_divisor (hsq d hd) hud
    have hup : ∀ i, 0 < u i := fun i => Nat.pos_of_dvd_of_pos (hud i) (hpos d hd i)
    have hphi : vectorPhi u ≠ 0 := by
      apply ne_of_gt
      unfold vectorPhi
      apply Finset.prod_pos
      intro i hi
      exact_mod_cast (Nat.totient_pos.mpr (hup i))
    unfold dualY
    field_simp
    rw [hmu]
    ring
  · have hno : ∀ d ∈ D, ¬ VectorDvd u d := by
      intro d hd hud
      exact hm ⟨d, hd, hud⟩
    have hz : (∑ d ∈ D, if VectorDvd u d then coeff d / vectorDen d else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      simp [hno d hd]
    rw [hz, dualY_eq_zero_of_no_multiple D coeff u hno]
    simp

/-- Exact collision expansion in forward `y` variables. -/
theorem massForm_eq_dual_edge_expansion {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hbound : ∀ d ∈ D, ∀ i, d i ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i)) :
    massForm D coeff =
      ∑ u ∈ boxTuples k R, ∑ s ∈ edgeBox k R,
        vectorPhi u * edgeMu s *
          (vectorMu (leftRequired u s) / vectorPhi (leftRequired u s) *
            dualY D coeff (leftRequired u s)) *
          (vectorMu (rightRequired u s) / vectorPhi (rightRequired u s) *
            dualY D coeff (rightRequired u s)) := by
  rw [massForm_eq_edge_expansion D coeff hpos hbound hsq]
  simp_rw [massInner_eq_dualY D coeff _ hpos hsq]

#print axioms massInner_eq_sum
#print axioms massInner_eq_dualY
#print axioms massForm_eq_dual_edge_expansion
#print axioms incidence_edge_factor
#print axioms mass_summand_eq_edge_expansion
#print axioms massForm_eq_edge_expansion

end Maynard.CollisionExpansion

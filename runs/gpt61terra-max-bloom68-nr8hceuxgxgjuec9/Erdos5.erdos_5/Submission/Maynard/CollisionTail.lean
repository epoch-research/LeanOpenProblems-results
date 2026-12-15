import Submission.Maynard.CollisionExpansion
import Submission.Maynard.SampledDiagonal

/-!
# The nontrivial directed-edge collision tail

The all-one edge vector is exactly the ordinary Selberg diagonal.  The true
separated mass form is that diagonal plus the sum over all nontrivial edge
vectors, and the previously defined signed collision form is the negative of
this tail.  The expansion is then specialized to the actual chosen `y`
variables.  No numerical estimate on the tail is claimed here.
-/

open Finset
open scoped BigOperators

namespace Maynard.CollisionTail

open Maynard.CoefficientSupport Maynard.IdealDiagonal Maynard.DualDiagonal
open Maynard.CoefficientInversion Maynard.SampledDiagonal Maynard.SeparatedForms
open Maynard.CollisionKernel Maynard.CollisionCoordinates Maynard.CollisionExpansion
open GPY.DivisorHarmonic

/-- One directed-edge term written in forward Selberg variables. -/
noncomputable def dualEdgeTerm {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (u : Fin k → ℕ) (s : Edge k → ℕ) : ℝ :=
  vectorPhi u * edgeMu s *
    (vectorMu (leftRequired u s) / vectorPhi (leftRequired u s) *
      dualY D coeff (leftRequired u s)) *
    (vectorMu (rightRequired u s) / vectorPhi (rightRequired u s) *
      dualY D coeff (rightRequired u s))

/-- The sum over all nontrivial directed-edge divisor vectors. -/
noncomputable def dualCollisionTail {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) : ℝ := by
  classical
  exact ∑ u ∈ boxTuples k R, ∑ s ∈ (edgeBox k R).erase trivialEdges,
    dualEdgeTerm D coeff u s

/-- The trivial-edge term is the corresponding Selberg diagonal term. -/
theorem dualEdgeTerm_trivial {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (u : Fin k → ℕ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i)) :
    dualEdgeTerm D coeff u trivialEdges = vectorPhi u * (massInner D coeff u) ^ 2 := by
  unfold dualEdgeTerm
  rw [(required_trivial u).1, (required_trivial u).2, edgeMu_trivial]
  rw [massInner_eq_dualY D coeff u hpos hsq]
  ring

/-- The sum of trivial-edge terms is exactly the ideal mass form. -/
theorem sum_trivial_edges_eq_ideal {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hbound : ∀ d ∈ D, ∀ i, d i ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i)) :
    (∑ u ∈ boxTuples k R, dualEdgeTerm D coeff u trivialEdges) = idealMassForm D coeff := by
  rw [idealMassForm_eq_diagonal D coeff hpos hbound]
  apply Finset.sum_congr rfl
  intro u hu
  rw [dualEdgeTerm_trivial D coeff u hpos hsq, massInner_eq_sum]

/-- Exact separated mass: ideal diagonal plus the nontrivial edge tail. -/
theorem massForm_eq_ideal_add_tail {k R : ℕ} (hR : 1 ≤ R)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hbound : ∀ d ∈ D, ∀ i, d i ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i)) :
    massForm D coeff = idealMassForm D coeff + dualCollisionTail (R := R) D coeff := by
  classical
  calc
    massForm D coeff = ∑ u ∈ boxTuples k R, ∑ s ∈ edgeBox k R,
        dualEdgeTerm D coeff u s := by
      exact massForm_eq_dual_edge_expansion D coeff hpos hbound hsq
    _ = ∑ u ∈ boxTuples k R, (dualEdgeTerm D coeff u trivialEdges +
        ∑ s ∈ (edgeBox k R).erase trivialEdges, dualEdgeTerm D coeff u s) := by
      apply Finset.sum_congr rfl
      intro u hu
      exact (Finset.add_sum_erase (edgeBox k R) (dualEdgeTerm D coeff u)
        (trivialEdges_mem_box hR)).symm
    _ = (∑ u ∈ boxTuples k R, dualEdgeTerm D coeff u trivialEdges) +
        dualCollisionTail (R := R) D coeff := by rw [Finset.sum_add_distrib]; rfl
    _ = _ := by rw [sum_trivial_edges_eq_ideal D coeff hpos hbound hsq]

/-- The original signed collision form is the negative of the nontrivial
edge tail. -/
theorem collisionForm_eq_neg_tail {k R : ℕ} (hR : 1 ≤ R)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hbound : ∀ d ∈ D, ∀ i, d i ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i)) :
    collisionForm D coeff = -dualCollisionTail (R := R) D coeff := by
  have h₁ := massForm_eq_ideal_add_tail hR D coeff hpos hbound hsq
  have h₂ := idealMassForm_eq_massForm_add_collision D coeff
  linarith

/-- The given `y` data extended by zero outside their finite support. -/
noncomputable def extendedY {k : ℕ} (Y : Finset (Fin k → ℕ))
    (y : (Fin k → ℕ) → ℝ) (u : Fin k → ℕ) : ℝ := by
  classical
  exact if u ∈ Y then y u else 0

/-- A directed-edge term expressed directly in the prescribed `y` values. -/
noncomputable def yEdgeTerm {k : ℕ} (Y : Finset (Fin k → ℕ))
    (y : (Fin k → ℕ) → ℝ) (u : Fin k → ℕ) (s : Edge k → ℕ) : ℝ :=
  vectorPhi u * edgeMu s *
    (vectorMu (leftRequired u s) / vectorPhi (leftRequired u s) *
      extendedY Y y (leftRequired u s)) *
    (vectorMu (rightRequired u s) / vectorPhi (rightRequired u s) *
      extendedY Y y (rightRequired u s))

theorem dualEdgeTerm_coefficient {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (u : Fin k → ℕ) (s : Edge k → ℕ) :
    dualEdgeTerm (validVectors k R W) (coefficient Y y) u s = yEdgeTerm Y y u s := by
  unfold dualEdgeTerm yEdgeTerm extendedY
  rw [dualY_coefficient Y y hY, dualY_coefficient Y y hY]

/-- The exact nontrivial collision tail for the inverse-form coefficients,
written entirely in the chosen `y` variables. -/
theorem coefficient_collisionTail_eq {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) :
    dualCollisionTail (R := R) (validVectors k R W) (coefficient Y y) =
      ∑ u ∈ boxTuples k R, ∑ s ∈ (edgeBox k R).erase trivialEdges, yEdgeTerm Y y u s := by
  unfold dualCollisionTail
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro s hs
  exact dualEdgeTerm_coefficient Y y hY u s

/-- Exact separated mass in terms of the selected `y` diagonal and the
nontrivial edge tail. -/
theorem coefficient_massForm_eq_diagonal_add_tail {k R W : ℕ} (hR : 1 ≤ R)
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) :
    massForm (validVectors k R W) (coefficient Y y) =
      (∑ u ∈ Y, (y u) ^ 2 / vectorPhi u) +
        ∑ u ∈ boxTuples k R, ∑ s ∈ (edgeBox k R).erase trivialEdges, yEdgeTerm Y y u s := by
  let D := validVectors k R W
  have hp : ∀ d ∈ D, ∀ i, 0 < d i := fun d hd => (mem_validVectors_iff.mp hd).1
  have hb : ∀ d ∈ D, ∀ i, d i ≤ R := by
    intro d hd i
    exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1 i)).2
  have hs : ∀ d ∈ D, Squarefree (∏ i, d i) := fun d hd => (mem_validVectors_iff.mp hd).2.2.1
  rw [massForm_eq_ideal_add_tail hR D (coefficient Y y) hp hb hs,
    idealMassForm_coefficient Y y hY, coefficient_collisionTail_eq Y y hY]

/-- A nonzero directed-edge term forces both required vectors into the
actual `y` support. -/
theorem yEdgeTerm_support {k : ℕ} (Y : Finset (Fin k → ℕ))
    (y : (Fin k → ℕ) → ℝ) (u : Fin k → ℕ) (s : Edge k → ℕ)
    (hn : yEdgeTerm Y y u s ≠ 0) :
    leftRequired u s ∈ Y ∧ rightRequired u s ∈ Y := by
  classical
  constructor
  · by_contra h
    exact hn (by simp [yEdgeTerm, extendedY, h])
  · by_contra h
    exact hn (by simp [yEdgeTerm, extendedY, h])

/-- Every edge divisor of a nonzero term is squarefree and coprime to the
pre-sieve modulus. -/
theorem edge_squarefree_coprime_of_nonzero {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (u : Fin k → ℕ) (s : Edge k → ℕ)
    (hn : yEdgeTerm Y y u s ≠ 0) (a : Edge k) :
    Squarefree (s a) ∧ Nat.Coprime W (s a) := by
  have hl := hY (yEdgeTerm_support Y y u s hn).1
  have hedges : EdgeDivides s (leftRequired u s) (rightRequired u s) :=
    ((required_dvd_iff u (leftRequired u s) (rightRequired u s) s).mp
      ⟨fun _ => dvd_rfl, fun _ => dvd_rfl⟩).2.2
  have hdiv : s a ∣ ∏ i, leftRequired u s i :=
    (hedges a).1.trans (Finset.dvd_prod_of_mem (leftRequired u s) (Finset.mem_univ a.val.1))
  have hv := mem_validVectors_iff.mp hl
  exact ⟨Squarefree.squarefree_of_dvd hdiv hv.2.2.1, Nat.Coprime.of_dvd_right hdiv hv.2.2.2⟩

#print axioms dualEdgeTerm_trivial
#print axioms sum_trivial_edges_eq_ideal
#print axioms massForm_eq_ideal_add_tail
#print axioms collisionForm_eq_neg_tail
#print axioms dualEdgeTerm_coefficient
#print axioms coefficient_collisionTail_eq
#print axioms coefficient_massForm_eq_diagonal_add_tail
#print axioms yEdgeTerm_support
#print axioms edge_squarefree_coprime_of_nonzero

end Maynard.CollisionTail

import Submission.Maynard.PrimeInnerSum
import Submission.Maynard.CollisionCoprime

/-!
# Prime collision factors and support

For a nonzero directed-edge prime term both required divisor vectors belong
to the valid support and the selected ordinary coordinate is one.  On that
support the `n/φ(n)²` local weights factor over ordinary coordinates and
collision edges.  These identities require no division by the `g` factors.
-/

open Finset
open scoped BigOperators

namespace Maynard.PrimeCollisionFactor

open Maynard.CoefficientSupport Maynard.IdealDiagonal Maynard.PrimeKernel
open Maynard.PrimeCollisionExpansion Maynard.PrimeGWeights Maynard.PrimeInnerBounds
open Maynard.CollisionKernel Maynard.CollisionCoordinates Maynard.CollisionCoprime
open Maynard.CollisionBound

/-- Product of real edge divisors. -/
noncomputable def edgeDen {k : ℕ} (s : Edge k → ℕ) : ℝ := ∏ a, (s a : ℝ)

/-- Product of `n/φ(n)²` over directed edges. -/
noncomputable def edgeB {k : ℕ} (s : Edge k → ℕ) : ℝ := ∏ a, B (s a)

theorem edgeB_nonneg {k : ℕ} (s : Edge k → ℕ) : 0 ≤ edgeB s :=
  Finset.prod_nonneg (fun a ha => B_nonneg _)

theorem vectorB_eq {k : ℕ} (u : Fin k → ℕ) :
    vectorB u = vectorDen u / vectorPhi u ^ 2 := by
  unfold vectorB B vectorDen vectorPhi
  rw [Finset.prod_div_distrib, Finset.prod_pow]

theorem edgeB_eq {k : ℕ} (s : Edge k → ℕ) :
    edgeB s = edgeDen s / edgePhi s ^ 2 := by
  unfold edgeB B edgeDen edgePhi
  rw [Finset.prod_div_distrib, Finset.prod_pow]

/-- The products of the required divisor coordinates factor over the
ordinary variables and all directed edges. -/
theorem required_vectorDen_factor {k R W : ℕ} {u : Fin k → ℕ} {s : Edge k → ℕ}
    (hv : ValidRequired (R := R) (W := W) u s) :
    vectorDen (leftRequired u s) = vectorDen u * edgeDen s ∧
      vectorDen (rightRequired u s) = vectorDen u * edgeDen s := by
  classical
  have hrow (i : Fin k) : (leftRequired u s i : ℝ) = (u i : ℝ) *
      ∏ a ∈ (Finset.univ : Finset (Edge k)).filter (fun a => a.val.1 = i), (s a : ℝ) := by
    rw [leftRequired_eq_product hv i, Nat.cast_mul, Nat.cast_prod]
  have hcol (i : Fin k) : (rightRequired u s i : ℝ) = (u i : ℝ) *
      ∏ a ∈ (Finset.univ : Finset (Edge k)).filter (fun a => a.val.2 = i), (s a : ℝ) := by
    rw [rightRequired_eq_product hv i, Nat.cast_mul, Nat.cast_prod]
  constructor
  · unfold vectorDen edgeDen
    simp_rw [hrow]
    rw [Finset.prod_mul_distrib, Finset.prod_fiberwise (Finset.univ : Finset (Edge k))
      (fun a => a.val.1) (fun a => (s a : ℝ))]
  · unfold vectorDen edgeDen
    simp_rw [hcol]
    rw [Finset.prod_mul_distrib, Finset.prod_fiberwise (Finset.univ : Finset (Edge k))
      (fun a => a.val.2) (fun a => (s a : ℝ))]

/-- Exact factorization of the local `B` products in either orientation. -/
theorem required_vectorB_factor {k R W : ℕ} {u : Fin k → ℕ} {s : Edge k → ℕ}
    (hv : ValidRequired (R := R) (W := W) u s) :
    vectorB (leftRequired u s) = vectorB u * edgeB s ∧
      vectorB (rightRequired u s) = vectorB u * edgeB s := by
  have hd := required_vectorDen_factor hv
  have hp := required_vectorPhi_factor hv
  constructor
  · rw [vectorB_eq, hd.1, hp.1, vectorB_eq, edgeB_eq, mul_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [vectorB_eq, hd.2, hp.2, vectorB_eq, edgeB_eq, mul_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- A nonzero prime inner transform has a retained coefficient vector that
is a coordinatewise multiple of the dual vector. -/
theorem exists_multiple_of_primeInner_ne_zero {k : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (i : Fin k) (u : Fin k → ℕ) (hn : primeInner D coeff i u ≠ 0) :
    ∃ d ∈ D, VectorDvd u d ∧ d i = 1 := by
  classical
  by_contra h
  have hz : primeInner D coeff i u = 0 := by
    rw [primeInner_eq_sum]
    apply Finset.sum_eq_zero
    intro d hd
    have hno : ¬ (VectorDvd u d ∧ d i = 1) := fun hd' => h ⟨d, hd, hd'⟩
    simp [hno]
  exact hn hz

/-- A nonzero prime edge term forces the left and right required vectors
onto the valid support. -/
theorem validRequired_of_primeEdgeTerm_ne_zero {k R W : ℕ}
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k) (u : Fin k → ℕ) (s : Edge k → ℕ)
    (hn : primeEdgeTerm (validVectors k R W) coeff i u s ≠ 0) :
    ValidRequired (R := R) (W := W) u s := by
  have hl : primeInner (validVectors k R W) coeff i (leftRequired u s) ≠ 0 := by
    intro hz
    exact hn (by simp [primeEdgeTerm, hz])
  have hr : primeInner (validVectors k R W) coeff i (rightRequired u s) ≠ 0 := by
    intro hz
    exact hn (by simp [primeEdgeTerm, hz])
  obtain ⟨d, hd, hdiv, hdi⟩ := exists_multiple_of_primeInner_ne_zero _ coeff i _ hl
  obtain ⟨e, he, hediv, hei⟩ := exists_multiple_of_primeInner_ne_zero _ coeff i _ hr
  exact ⟨valid_of_vectorDvd hd hdiv, valid_of_vectorDvd he hediv⟩

/-- A nonzero prime edge term forces the ordinary selected divisor to be one. -/
theorem selected_eq_one_of_primeEdgeTerm_ne_zero {k R W : ℕ}
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k) (u : Fin k → ℕ) (s : Edge k → ℕ)
    (hn : primeEdgeTerm (validVectors k R W) coeff i u s ≠ 0) : u i = 1 := by
  have hl : primeInner (validVectors k R W) coeff i (leftRequired u s) ≠ 0 := by
    intro hz
    exact hn (by simp [primeEdgeTerm, hz])
  obtain ⟨d, hd, hdiv, hdi⟩ := exists_multiple_of_primeInner_ne_zero _ coeff i _ hl
  have h : u i ∣ 1 := by
    rw [← hdi]
    exact ((required_components_divide u s).1 i).trans (hdiv i)
  exact Nat.dvd_one.mp h

/-- All edge divisors of a nonzero prime term are squarefree and coprime to
the wheel. -/
theorem edge_squarefree_coprime_of_primeEdgeTerm_ne_zero {k R W : ℕ}
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k) (u : Fin k → ℕ) (s : Edge k → ℕ)
    (hn : primeEdgeTerm (validVectors k R W) coeff i u s ≠ 0) (a : Edge k) :
    Squarefree (s a) ∧ Nat.Coprime W (s a) := by
  have hv := validRequired_of_primeEdgeTerm_ne_zero coeff i u s hn
  have hdiv : s a ∣ ∏ j, leftRequired u s j :=
    ((required_components_divide u s).2.2 a).1.trans
      (Finset.dvd_prod_of_mem (leftRequired u s) (Finset.mem_univ a.val.1))
  have hl := mem_validVectors_iff.mp hv.1
  exact ⟨Squarefree.squarefree_of_dvd hdiv hl.2.2.1, Nat.Coprime.of_dvd_right hdiv hl.2.2.2⟩

#print axioms required_vectorDen_factor
#print axioms required_vectorB_factor
#print axioms exists_multiple_of_primeInner_ne_zero
#print axioms validRequired_of_primeEdgeTerm_ne_zero
#print axioms selected_eq_one_of_primeEdgeTerm_ne_zero
#print axioms edge_squarefree_coprime_of_primeEdgeTerm_ne_zero

end Maynard.PrimeCollisionFactor

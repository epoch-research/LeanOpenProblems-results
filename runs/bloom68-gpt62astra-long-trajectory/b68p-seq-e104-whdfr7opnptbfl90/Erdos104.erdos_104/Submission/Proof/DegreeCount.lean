import Submission.Proof.Basic
import Submission.Proof.PairProduct
import Submission.Proof.RootLayers

/-! # Univariate degree test for the specified circle count

This uses the complex plane isometry and the filtered product to express exactly
`Audit104.Counting.unitCircleCount` as a polynomial gcd degree drop. The required uniform
subquadratic estimate on that drop is an equivalent problem, not an assumption.
-/

open scoped EuclideanGeometry
open EuclideanGeometry Polynomial

namespace Audit104.PairRoots
noncomputable section

/-- Complex coordinates for the plane used in the problem statement. -/
def coords : ℝ² ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- The coordinate change transports pins injectively. -/
def toComplex (P : Finset ℝ²) : Finset ℂ := P.map coords.toEquiv.toEmbedding

@[simp] theorem card_toComplex (P : Finset ℝ²) : (toComplex P).card = P.card := Finset.card_map _

/-- Complex unit-distance filtering counts precisely the specified points of a unit sphere. -/
theorem transport_incident (P : Finset ℝ²) (s : Sphere ℝ²) (hs : s.radius = 1) :
    (incident (toComplex P) (coords s.center)).card = {p ∈ (P : Set ℝ²) | p ∈ s}.ncard := by
  classical
  rw [← pts_card, incident, toComplex, Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card (Finset.filter_congr ?_)
  intro x _
  change ‖coords x - coords s.center‖ = 1 ↔ x ∈ s
  rw [← dist_eq_norm, coords.dist_map, mem_sphere, hs]

/-- Exactly the distinct roots of multiplicity at least three are counted. -/
theorem unitCircleCount_eq_highRootCount (P : Finset ℝ²) :
    Audit104.Counting.unitCircleCount P = PolynomialLayers.highRootCount (product (toComplex P)) := by
  classical
  apply Set.ncard_congr (fun s _ ↦ coords s.center)
  · rintro s ⟨hs, hc⟩
    change 3 ≤ (product _).rootMultiplicity _
    rwa [three_le_rootMultiplicity_product_iff, transport_incident P s hs]
  · rintro s t ⟨hs, _⟩ ⟨ht, _⟩ h
    exact Sphere.ext (coords.injective h) (hs.trans ht.symm)
  · intro z hz
    let s : Sphere ℝ² := ⟨coords.symm z, 1⟩
    have he : coords s.center = z := coords.apply_symm_apply z
    refine ⟨s, ⟨rfl, ?_⟩, he⟩
    rw [← transport_incident P s rfl, he, ← three_le_rootMultiplicity_product_iff]
    exact hz

/-- A purely univariate expression; no count of roots appears on the right. -/
def degreeDrop (P : Finset ℂ) : ℕ :=
  let H := PolynomialLayers.core (product P)
  H.natDegree - (gcd H H.derivative).natDegree

theorem unitCircleCount_eq_degreeDrop (P : Finset ℝ²) :
    Audit104.Counting.unitCircleCount P = degreeDrop (toComplex P) :=
  (unitCircleCount_eq_highRootCount P).trans
    (PolynomialLayers.highRootCount_eq_degree_drop (product_ne_zero _))

/-- Every complex pin list comes from a pin list in the Euclidean plane. -/
theorem toComplex_surjective : Function.Surjective toComplex := by
  intro P
  refine ⟨P.map coords.symm.toEquiv.toEmbedding, ?_⟩
  ext z
  simp [toComplex]

/-- The conjecture is equivalent to uniform sparsity of this degree drop over complex pin lists. -/
theorem erdos104_iff_degreeDrop : Audit104.Counting.Subquadratic ↔
    ∀ b : ℕ, ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → b * degreeDrop P ≤ P.card^2 := by
  rw [← sparse_iff_full]
  constructor
  · intro h b
    obtain ⟨N, hN⟩ := h b
    refine ⟨N, ?_⟩
    intro P
    obtain ⟨P, rfl⟩ := toComplex_surjective P
    rw [← unitCircleCount_eq_degreeDrop, card_toComplex]
    exact hN P
  · intro h b
    obtain ⟨N, hN⟩ := h b
    refine ⟨N, ?_⟩
    intro P hP
    simpa only [← unitCircleCount_eq_degreeDrop, card_toComplex] using
      hN (toComplex P) (by simpa only [card_toComplex] using hP)

end
end Audit104.PairRoots

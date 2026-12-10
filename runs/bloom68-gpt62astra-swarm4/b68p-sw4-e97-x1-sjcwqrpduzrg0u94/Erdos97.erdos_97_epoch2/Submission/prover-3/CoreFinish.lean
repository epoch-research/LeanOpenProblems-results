import Submission.CoreGraph

/-!
# A Euclidean witness from strictly supported complex points

Strict support makes the point assignment injective and separates each image point from
its companions' convex hull. Mapping the neighbor finset through the same embedding
preserves both its cardinality and its unit distances.
-/

namespace E97Core
open EuclideanGeometry

/-- Strict support and the bar equations give a nonempty convex-independent point set
in the Euclidean plane with at least four unit neighbors at every point. -/
theorem finish_witness (x : Row → ℝ)
    (hsupport : ∀ a : Idx, ∃ L : ℂ →ₗ[ℝ] ℝ,
      ∀ b : Idx, b ≠ a → L (point x b) < L (point x a))
    (hbar : ∀ e, barF x e = 0) :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧
      ∀ p ∈ A, 4 ≤ (A.filter fun q ↦ dist p q = (1 : ℝ)).card := by
  have hinj : Function.Injective (point x) := by
    intro a b hab
    by_contra hne
    obtain ⟨L, hL⟩ := hsupport b
    exact (hL a hne).ne (congrArg L hab)
  let e : ℂ ≃ₗᵢ[ℝ] ℝ² := Complex.orthonormalBasisOneI.repr
  let f : Idx ↪ ℝ² := ⟨fun a ↦ e (point x a), e.injective.comp hinj⟩
  -- Keep the universal finset symbolic rather than reducing the million rotation sectors.
  let : Fintype Idx := Fintype.ofFinite Idx
  let A : Finset ℝ² := Finset.univ.map f
  refine ⟨A, Finset.map_nonempty.mpr Finset.univ_nonempty, ?_, ?_⟩
  · intro p hp hhull
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨L, hL⟩ := hsupport a
    let L' : ℝ² →ₗ[ℝ] ℝ := L.comp e.symm.toLinearEquiv.toLinearMap
    have heval (b : Idx) : L' (f b) = L (point x b) :=
      congrArg L (e.symm_apply_apply (point x b))
    have hsub : (A : Set ℝ²) \ {f a} ⊆ {q | L' q < L' (f a)} := by
      rintro q ⟨hq, hqa⟩
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hq
      have hba : b ≠ a := fun h ↦ hqa (Set.mem_singleton_iff.mpr (congrArg f h))
      simpa only [Set.mem_ofPred_eq, heval] using hL b hba
    exact (lt_irrefl (L' (f a))) (convexHull_min hsub (convex_halfSpace_lt L'.isLinear _) hhull)
  · intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨T, hcard, hdist⟩ := point_neighbors x hbar a
    have hsub : T.map f ⊆ A.filter (fun q ↦ dist (f a) q = 1) := by
      intro q hq
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem f (Finset.mem_univ b),
        (e.dist_map _ _).trans (hdist b hb)⟩
    simpa only [Finset.card_map, hcard] using Finset.card_le_card hsub

end E97Core

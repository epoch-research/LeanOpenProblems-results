import FormalConjecturesUtil

/-! # Transfer strict complex support and equal-radius witnesses to the Euclidean plane -/

open EuclideanGeometry
open scoped InnerProductSpace

namespace E97

/-- A strictly supported finite complex configuration with four equal-radius successors at
    each index gives a convex-independent plane finset with the same four-point property. -/
theorem transfer {σ : Type*} [Finite σ] [Nonempty σ] (P : σ → ℂ)
    (hsupport : ∀ i, ∃ u : ℂ, ∀ j, j ≠ i → ((starRingEnd ℂ u) * (P j - P i)).re < 0)
    (hsucc : ∀ i, ∃ r : ℝ, ∃ v : Fin 4 ↪ σ, 0 < r ∧ ∀ t, ‖P (v t) - P i‖ = r) :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧
      ∀ p ∈ A, ∃ r : ℝ, 0 < r ∧ (A.filter fun q ↦ dist p q = r).card ≥ 4 := by
  classical
  let := Fintype.ofFinite σ
  have hinj : Function.Injective P := by
    intro i j hij
    by_contra hne
    obtain ⟨u, hu⟩ := hsupport j
    simpa [hij] using hu i hne
  let e : ℂ ≃ₗᵢ[ℝ] ℝ² := Complex.orthonormalBasisOneI.repr
  let f : σ ↪ ℝ² := ⟨fun i ↦ e (P i), e.injective.comp hinj⟩
  let A : Finset ℝ² := Finset.univ.map f
  refine ⟨A, Finset.map_nonempty.mpr Finset.univ_nonempty, ?_, ?_⟩
  · intro p hp hHull
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨u, hu⟩ := hsupport i
    -- All other sites, hence their convex hull, lie in a strict open half-space.
    let L : ℝ² →ₗ[ℝ] ℝ := innerₛₗ ℝ (e u)
    have hsub : (↑A : Set ℝ²) \ {f i} ⊆ {q | L q < L (f i)} := by
      rintro q ⟨hq, hne⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hq
      have hji : j ≠ i := fun h ↦ hne (by simp [h])
      change ⟪e u, e (P j)⟫_ℝ < ⟪e u, e (P i)⟫_ℝ
      rw [e.inner_map_map, e.inner_map_map, ← sub_neg, ← inner_sub_right, Complex.inner, mul_comm]
      exact hu j hji
    exact (lt_irrefl (L (f i))) (convexHull_min hsub (convex_halfSpace_lt L.isLinear _) hHull)
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨r, v, hr, hv⟩ := hsucc i
    refine ⟨r, hr, ?_⟩
    -- Mapping the four indices by an embedding keeps all four witnesses distinct.
    have hsub : Finset.univ.map (v.trans f) ⊆ A.filter (fun q ↦ dist (f i) q = r) := by
      intro q hq
      obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem f (Finset.mem_univ _), ?_⟩
      change dist (e (P i)) (e (P (v t))) = r
      rw [e.dist_map, dist_comm, dist_eq_norm, hv]
    simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hsub

end E97

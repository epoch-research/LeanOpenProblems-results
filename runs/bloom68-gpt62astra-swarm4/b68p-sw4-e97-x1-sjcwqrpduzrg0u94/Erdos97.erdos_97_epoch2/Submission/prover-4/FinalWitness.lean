import Submission.BarGraph

/-! # The finite plane witness from strict support and the bar equations -/

namespace E97Core
open EuclideanGeometry

private theorem witness_of_support {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℂ)
    (hs : ∀ i, ∃ L : ℂ →ₗ[ℝ] ℝ, ∀ j, j ≠ i → L (w j) < L (w i))
    (hn : ∀ i, ∃ f : Fin 4 → ι, Function.Injective f ∧ ∀ k, dist (w i) (w (f k)) = 1) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin 2)), A.Nonempty ∧ ConvexIndep A ∧
      ∀ p ∈ A, 4 ≤ (A.filter (fun q => dist p q = 1)).card := by
  classical
  let E := Complex.orthonormalBasisOneI.repr
  let P : ι → EuclideanSpace ℝ (Fin 2) := fun i => E (w i)
  have hpoint : Function.Injective w := by
    intro i j h
    by_contra hij
    obtain ⟨L, hL⟩ := hs j
    exact (ne_of_lt (hL i hij)) (congrArg L h)
  have hP : Function.Injective P := E.injective.comp hpoint
  let A := Finset.univ.image P
  have hmem (i : ι) : P i ∈ A := Finset.mem_image_of_mem P (Finset.mem_univ i)
  have hlabel {p} (hp : p ∈ A) : ∃ i, P i = p := by
    obtain ⟨i, -, hi⟩ := (Finset.mem_image (s := Finset.univ) (f := P)).mp hp
    exact ⟨i, hi⟩
  refine ⟨A, ⟨_, hmem (Classical.arbitrary ι)⟩, ?_, ?_⟩
  · intro p hp hhull
    obtain ⟨i, rfl⟩ := hlabel hp
    obtain ⟨L, hL⟩ := hs i
    let M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := L.comp E.symm.toLinearEquiv.toLinearMap
    have hM (j : ι) : M (P j) = L (w j) := by
      change L (E.symm (E (w j))) = _
      rw [E.symm_apply_apply]
    have hsub : (A : Set _) \ {P i} ⊆ {q | M q < M (P i)} := by
      intro q hq
      obtain ⟨j, rfl⟩ := hlabel hq.1
      have hji : j ≠ i := fun h => hq.2 (congrArg P h)
      change M (P j) < M (P i)
      simpa only [hM] using hL j hji
    exact (lt_irrefl (M (P i))) (convexHull_min hsub (convex_halfSpace_lt M.isLinear _) hhull)
  · intro p hp
    obtain ⟨i, rfl⟩ := hlabel hp
    obtain ⟨f, hf, hd⟩ := hn i
    let g : Fin 4 ↪ EuclideanSpace ℝ (Fin 2) := ⟨P ∘ f, hP.comp hf⟩
    have hsub : Finset.univ.map g ⊆ A.filter (fun q => dist (P i) q = 1) := by
      intro q hq
      obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hq
      exact Finset.mem_filter.mpr ⟨hmem (f k), (E.dist_map _ _).trans (hd k)⟩
    simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hsub

/-- The exposed labels give distinct vertices in the plane, and the four labels
provided by the bar graph give four distinct unit-distance neighbors there. -/
theorem finish_witness (z : Row → ℝ)
    (hs : ∀ i : Idx, ∃ L : ℂ →ₗ[ℝ] ℝ, ∀ j : Idx, j ≠ i → L (point z j) < L (point z i))
    (hb : ∀ e, barF z e = 0) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin 2)), A.Nonempty ∧ ConvexIndep A ∧
      ∀ p ∈ A, 4 ≤ (A.filter (fun q => dist p q = 1)).card :=
  witness_of_support (point z) hs (fourLabels hb)

end E97Core

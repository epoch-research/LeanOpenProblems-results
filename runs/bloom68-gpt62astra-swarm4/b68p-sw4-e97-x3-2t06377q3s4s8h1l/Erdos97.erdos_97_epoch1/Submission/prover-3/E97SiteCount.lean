import Submission.E97Distances

/-! # From four labeled neighbors to a positive distance of multiplicity four -/

open EuclideanGeometry

namespace E97

theorem rich_finite_image {E : Type*} [Fintype E] [Nonempty E] (p : E → ℝ²)
    (inj : Function.Injective p) (cvx : ConvexIndep (Finset.univ.image p : Finset ℝ²))
    (next : E → Fin 4 → E) (hn : ∀ i, Function.Injective (next i))
    (hv : ∀ i, ∃ r : ℝ, 0 < r ∧ ∀ k, dist (p i) (p (next i k)) = r) :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ ∀ z ∈ A, ∃ r : ℝ, 0 < r ∧
        4 ≤ (A.filter (fun a => dist z a = r)).card := by
  classical
  let A := Finset.univ.image p
  refine ⟨A, Finset.univ_nonempty.image _, cvx, ?_⟩
  intro z hz
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨r, hr, heq⟩ := hv i
  let g : Fin 4 → ℝ² := fun k => p (next i k)
  have hsub : Finset.univ.image g ⊆ A.filter (fun a => dist (p i) a = r) := by
    rintro _ h
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem p (Finset.mem_univ _), heq k⟩
  have hcard : (Finset.univ.image g).card = 4 := by
    rw [Finset.card_image_of_injective (f := g) _ (inj.comp (hn i))]
    simp
  exact ⟨r, hr, hcard ▸ Finset.card_le_card hsub⟩

end E97

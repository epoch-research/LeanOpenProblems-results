import FormalConjecturesUtil

/-! # Radial separation and equidistant sets in the Euclidean plane -/

open EuclideanGeometry

namespace E97D

/-- A strict radial separator exposes each complex site in the real plane. -/
theorem of_complex {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℂ)
    (hne : ∀ i, p i ≠ 0) (hsep : ∀ i j, i ≠ j → (p j / p i).re < 1)
    (hw : ∀ i, ∃ w : Fin 4 → ι, Function.Injective w ∧
      ∃ r : ℝ, 0 < r ∧ ∀ s, ‖p i - p (w s)‖ = r) :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep (A : Set ℝ²) ∧
      ∀ q ∈ A, ∃ r : ℝ, 0 < r ∧ 4 ≤ (A.filter fun q' ↦ dist q q' = r).card := by
  classical
  let e := Complex.orthonormalBasisOneI.repr
  let q : ι → ℝ² := fun i => e (p i)
  let L (i : ι) (v : ℝ²) : ℝ := (e.symm v / p i).re
  have Llin (i : ι) : IsLinearMap ℝ (L i) := by
    constructor
    · intro a b
      simp [L, add_div]
    · intro a b
      simp [L, mul_div_assoc, Complex.mul_re]
  have Ldiag (i : ι) : L i (q i) = 1 := by simp [L, q, hne]
  have Loff (i j : ι) (h : i ≠ j) : L i (q j) < 1 := by simpa [L, q] using hsep i j h
  have hq : Function.Injective q := by
    intro i j hij
    by_contra h
    simpa [← hij, Ldiag] using Loff i j h
  let A : Finset ℝ² := Finset.univ.image q
  have memA (i : ι) : q i ∈ A := Finset.mem_image_of_mem q (Finset.mem_univ _)
  refine ⟨A, ⟨_, memA (Classical.arbitrary ι)⟩, ?_, ?_⟩
  · intro a ha hh
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
    have out : L i (q i) < 1 := by
      apply convexHull_min (t := {v : ℝ² | L i v < 1}) ?_ (convex_halfSpace_lt (Llin i) _) hh
      rintro b ⟨hb, hne'⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hb
      exact Loff i j (fun h => hne' (h ▸ rfl))
    simp [Ldiag] at out
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨w, hw, r, hr, hwr⟩ := hw i
    refine ⟨r, hr, ?_⟩
    have sub : Finset.univ.image (q ∘ w) ⊆ A.filter (fun b => dist (q i) b = r) := by
      intro b hb
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hb
      refine Finset.mem_filter.2 ⟨memA _, ?_⟩
      change dist (e _) (e _) = _
      rw [e.dist_map, dist_eq_norm, hwr]
    simpa [Finset.card_image_of_injective _ (hq.comp hw)] using Finset.card_le_card sub

end E97D

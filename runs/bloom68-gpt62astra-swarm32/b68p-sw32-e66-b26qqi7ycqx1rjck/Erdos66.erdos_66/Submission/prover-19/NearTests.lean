import Submission.CanonicalNear

/-! # From a finite table of physical test targets to a fine row budget -/
namespace Erdos66.NearStage
open Finset Filter NearRows Roll
open scoped Topology

/-- Representatives in `s` suffice. No relation between low and high components of
separately chosen target codes, nor even membership of `s` in the stage, is required. -/
theorem Fine.of_tests (c : Chart) (H : ℕ → ℝ)
    (hH : Tendsto (fun k ↦ H k / c.scale k) atTop (𝓝 0))
    (hT : ∀ᶠ k in atTop, ∃ s : Finset ℕ, (s.card : ℝ) ≤ Real.exp (H k) ∧
      ∀ n ∈ c.window k, ∃ n' ∈ s, ∀ u ∈ V c k, ∀ v ∈ V c k, W c k n' u v = W c k n u v) :
    Fine c (V c) (matrix c) := by
  refine ⟨H, hH, ?_⟩
  filter_upwards [hT] with k hT
  obtain ⟨s,hs,h⟩ := hT
  have incl : shapes c (V c) (matrix c) k ⊆ s.image (matrix c k) := by
    rintro f hf
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hf
    obtain ⟨n',hn',hW⟩ := h n hn
    exact mem_image.mpr ⟨n',hn',matrix_congr c k n' (fun u v ↦ hW u u.2 v v.2)⟩
  exact (Nat.cast_le.mpr ((card_le_card incl).trans card_image_le)).trans hs

end Erdos66.NearStage

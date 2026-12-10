import Submission.LineGeom20

/-! # Little-o for the actual selected sites of a two-role same-line configuration -/
namespace Erdos104.PairedEnds
open Finset Filter
open scoped Affine EuclideanGeometry

/-- `o` is injective only on the occupied identifiers. The third role is unrestricted.
In particular take `o := id`, `a,b,c := m.a,m.b,m.c` and any `S ⊆ m.sites`. -/
theorem sameLineSites (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (S : Finset ℝ²) (o a b c : ℝ² → ℝ²)
    (x y : ℝ²), x ≠ y → Set.InjOn o S →
    (S.image a).card ≤ n → (S.image b).card ≤ n → (S.image c).card ≤ n →
    (∀ q ∈ S, a q ∈ line[ℝ,x,y] ∧ b q ∈ line[ℝ,x,y]) →
    (∀ q ∈ S, a q ≠ b q ∧ a q ≠ c q ∧ b q ≠ c q ∧
      dist (o q) (a q) = 1 ∧ dist (o q) (b q) = 1 ∧ dist (o q) (c q) = 1) → k*S.card ≤ n^2 := by
  filter_upwards [LineGeom20.plane_line k] with n H
  intro S o a b c x y hxy ho ha hb hc line unit
  rw [← card_image_of_injOn ho]
  apply H (S.image a) (S.image b) (S.image c) (S.image o) x y hxy ha hb hc
    (forall_mem_image.mpr fun q hq => (line q hq).1) (forall_mem_image.mpr fun q hq => (line q hq).2)
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact ⟨_, mem_image_of_mem _ hq, _, mem_image_of_mem _ hq, _, mem_image_of_mem _ hq, unit q hq⟩

end Erdos104.PairedEnds

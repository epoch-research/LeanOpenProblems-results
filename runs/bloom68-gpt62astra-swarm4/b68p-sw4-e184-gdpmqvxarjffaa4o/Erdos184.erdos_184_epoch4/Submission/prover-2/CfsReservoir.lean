import Submission.CfsLayers
import Submission.CfsRoute
import Submission.CfsHit
import Submission.PathFamily

/-! # A common routing reservoir in an expander -/

namespace EGApprox
open Finset

/-- One small reservoir suffices for all distinct terminal pairs outside it and all
admissible forbidden edge sets. -/
theorem exists_cfs_routable {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hk : 1000 ≤ k) (hn : Fintype.card V ≤ k ^ 100) (hex : Expands G univ (8 * k ^ 95)) :
    ∃ U : Finset V, U.card ≤ k ^ 76 ∧ CfsRoutable G univ U k := by
  classical
  have hn' : (univ : Finset V).card ≤ k ^ 100 := by simpa only [card_univ] using hn
  have hlayer := layered_of_expands G univ k hk hn' hex
  choose! lv hzero htarget hdepth hroot hrich using
    fun (x y : V) (hxy : x ≠ y) ↦ hlayer x (mem_univ _) y (mem_univ _) hxy
  -- Only vertices above level one need rich predecessor lists.
  let T := (univ : Finset (V × V × V)).filter fun (x, y, z) ↦ x ≠ y ∧ 1 < lv x y z
  let pred : V × V × V → Finset V := fun (x, y, z) ↦ univ.filter fun u ↦
    G.Adj z u ∧ 0 < lv x y u ∧ lv x y u < lv x y z
  let F := T.image pred
  have hF : F.card ≤ k ^ 300 := calc
    F.card ≤ T.card := card_image_le
    _ ≤ (univ : Finset (V × V × V)).card := card_filter_le ..
    _ = Fintype.card V ^ 3 := by simp [Fintype.card_prod, pow_succ, mul_assoc]
    _ ≤ (k ^ 100) ^ 3 := Nat.pow_le_pow_left hn 3
    _ = k ^ 300 := by rw [← pow_mul]
  have hsets : ∀ L ∈ F, L ⊆ univ ∧ k ^ 89 ≤ L.card := by
    intro L hL
    obtain ⟨⟨x, y, z⟩, ht, rfl⟩ := mem_image.mp hL
    obtain ⟨hxy, hhigh⟩ := (mem_filter.mp ht).2
    exact ⟨subset_univ _, hrich x y hxy z (mem_univ _) hhigh⟩
  obtain ⟨U, _, hsize, hhit⟩ := rich_hit univ F k hk hn' hF hsets
  refine ⟨U, hsize, ?_⟩
  intro x _ y _ hxy A hA hAx hAy
  have hx0 := hzero x y hxy
  refine cfs_route (U := U) (lv := lv x y) hk hx0 (htarget x y hxy)
    (hdepth x y hxy y (mem_univ _)) ?_ ?_ hA hAx hAy
  · intro z _ hhigh
    have ht : (x, y, z) ∈ T := mem_filter.mpr ⟨mem_univ _, hxy, hhigh⟩
    apply (hhit _ (mem_image_of_mem pred ht)).trans (card_le_card ?_)
    intro u hu
    obtain ⟨hp, huU⟩ := mem_inter.mp hu
    exact mem_filter.mpr ⟨huU, (mem_filter.mp hp).2⟩
  · intro u _ h1
    apply (hroot x y hxy u (mem_univ _) h1.le).resolve_left
    rintro rfl
    omega

end EGApprox

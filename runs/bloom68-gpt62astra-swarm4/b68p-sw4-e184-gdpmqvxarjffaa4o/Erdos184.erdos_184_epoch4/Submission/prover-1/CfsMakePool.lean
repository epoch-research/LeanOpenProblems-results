import Submission.PathFamily
import Submission.CfsLayers
import Submission.CfsHit
import Submission.CfsRoute

/-! # One routing pool for all terminal pairs in an expander -/

namespace EGApprox
open Finset

/-- A small pool works simultaneously for every pair of terminals and every admissible
forbidden edge set. The pool is chosen from the predecessor lists before any routing request. -/
theorem exists_cfsRoutable {V : Type*} [Fintype V] (G : SimpleGraph V) (W : Finset V)
    (k : ℕ) (hk : 1000 ≤ k) (hn : W.card ≤ k ^ 100) (h : Expands G W (8 * k ^ 95)) :
    ∃ U ⊆ W, U.card ≤ k ^ 76 ∧ CfsRoutable G W U k := by
  classical
  choose! lv hzero htarget hdepth hroot hrich using layered_of_expands G W k hk hn h
  let T := (W ×ˢ (W ×ˢ W)).filter fun (x, y, z) ↦ x ≠ y ∧ 1 < lv x y z
  let pred : V × V × V → Finset V := fun (x, y, z) ↦ W.filter fun u ↦
    G.Adj z u ∧ 0 < lv x y u ∧ lv x y u < lv x y z
  let F := T.image pred
  have hF : F.card ≤ k ^ 300 := calc
    F.card ≤ T.card := card_image_le
    _ ≤ (W ×ˢ (W ×ˢ W)).card := card_filter_le ..
    _ = W.card ^ 3 := by rw [card_product, card_product]; ring
    _ ≤ (k ^ 100) ^ 3 := Nat.pow_le_pow_left hn 3
    _ = k ^ 300 := by rw [← pow_mul]
  have hsets : ∀ L ∈ F, L ⊆ W ∧ k ^ 89 ≤ L.card := by
    intro L hL
    obtain ⟨⟨x, y, z⟩, ht, rfl⟩ := mem_image.mp hL
    simp only [T, mem_filter, mem_product] at ht
    obtain ⟨⟨hx, hy, hz⟩, hxy, hhigh⟩ := ht
    exact ⟨filter_subset .., hrich x hx y hy hxy z hz hhigh⟩
  obtain ⟨U, hUW, hsize, hhit⟩ := rich_hit W F k hk hn hF hsets
  refine ⟨U, hUW, hsize, ?_⟩
  intro x hx y hy hxy A hA hAx hAy
  have hxW := (mem_sdiff.mp hx).1
  have hyW := (mem_sdiff.mp hy).1
  have hx0 := hzero x hxW y hyW hxy
  refine cfs_route (U := U) (lv := lv x y) hk hx0 (htarget x hxW y hyW hxy)
    (hdepth x hxW y hyW hxy y hyW) ?_ ?_ hA hAx hAy
  · intro z hz hhigh
    have hzW : z ∈ W := insert_subset hyW hUW hz
    have ht : (x, y, z) ∈ T := mem_filter.mpr
      ⟨mem_product.mpr ⟨hxW, mem_product.mpr ⟨hyW, hzW⟩⟩, hxy, hhigh⟩
    apply (hhit _ (mem_image_of_mem pred ht)).trans (card_le_card ?_)
    intro u hu
    obtain ⟨hp, huU⟩ := mem_inter.mp hu
    exact mem_filter.mpr ⟨huU, (mem_filter.mp hp).2⟩
  · intro u hu h1
    apply (hroot x hxW y hyW hxy u (hUW hu) h1.le).resolve_left
    rintro rfl
    omega

end EGApprox

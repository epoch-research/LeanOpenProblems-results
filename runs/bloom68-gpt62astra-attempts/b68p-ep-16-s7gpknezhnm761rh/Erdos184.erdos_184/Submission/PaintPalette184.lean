import Submission.PaintLaw184
import Submission.PaintLists184

/-! The complete family of finite palette tests and its deterministic consequences. -/
namespace EG184.Painting

noncomputable section
open Finset Label184
set_option linter.style.openClassical false
open scoped Classical
set_option exponentiation.threshold 4096
universe u
variable {V : Type u} {t : ℕ} (J : Scene V t) (B : Smooth J) (L : LayerFamily J)

/-- We can afford to test all five colors on each mask. -/
def palTests : Finset (Finset V × Fin 5) := (insert (richMask J B) (masks J L)) ×ˢ univ

theorem pal_count (ht : 10 ≤ t) : (palTests J B L).card ≤ 10 * t^2010 := by
  simp only [palTests, card_product, card_univ, Fintype.card_fin]
  have h := card_insert_le (richMask J B) (masks J L)
  have h' := masks_count J (by omega) L
  have ht' : 0 < t^2010 := pow_pos (by omega) _
  omega

theorem pal_tail [Fintype V] (ht : 10 ≤ t) {i : Finset V × Fin 5} (hi : i ∈ palTests J B L) :
    (paintLaw V).prob (fun x => ¬ ListGood i.1 i.2 x) ≤ decay t := by
  apply list_tail (by omega)
  rcases mem_insert.mp (mem_product.mp hi).1 with he | hs
  · rw [he]; exact rich_large J ht B
  · exact (Nat.pow_le_pow_right (by omega : 1 ≤ t) (by decide : 200 ≤ 990)).trans
      (mask_spec J (by omega) L hs).2

variable {col : V → Fin 5}

theorem rich_of_pal (ht : 10 ≤ t) (h : ∀ i ∈ palTests J B L, ListGood i.1 i.2 col) :
    J.U.card ≤ 10^14 * (J.S ∩ active J B.Z col).card := by
  have h0 := h (richMask J B, 0) (mem_product.mpr ⟨mem_insert_self .., mem_univ _⟩)
  have he : paletteCount (richMask J B) (fun _ y => y = (0 : Fin 5)) col = (J.S ∩ active J B.Z col).card := by
    rw [← rich_filter_eq J B col]
    apply congrArg Finset.card; ext; simp
  change colors.mass 0 * (richMask J B).card / 2 ≤ (paletteCount _ _ col : ℝ) at h0
  rw [he, mass_zero] at h0
  have hs : (J.U.card : ℝ) ≤ 10 * (richMask J B).card := by exact_mod_cast rich_size J ht B
  dsimp only [bias] at h0
  exact_mod_cast (show (J.U.card : ℝ) ≤ 10^14 * (J.S ∩ active J B.Z col).card by
    linarith only [h0, hs, Nat.cast_nonneg (α := ℝ) (J.S ∩ active J B.Z col).card])

theorem dense_of_pal (ht : 10 ≤ t) (h : ∀ i ∈ palTests J B L, ListGood i.1 i.2 col)
    {s : Finset V} (hs : s ∈ masks J L) (g : Bool) : t^980 ≤ (s ∩ colorSet J col (Ycol g)).card := by
  obtain ⟨hU,hbig⟩ := mask_spec J (by omega) L hs
  have hn := (Router.scale_le (by omega : 1 ≤ t) ht (by decide : 980 + 1 ≤ 990)).trans hbig
  have hn' : 10 * (t : ℝ)^980 ≤ s.card := by exact_mod_cast hn
  have he : paletteCount s (fun _ y => y = Ycol g) col = (s ∩ colorSet J col (Ycol g)).card := by
    apply congrArg Finset.card
    ext v
    simp only [colorSet, mem_inter, mem_filter]
    exact ⟨fun hv => ⟨hv.1, hU hv.1, hv.2⟩, fun hv => ⟨hv.1,hv.2.2⟩⟩
  have h₁ := h (s, Ycol g) (mem_product.mpr ⟨mem_insert_of_mem hs, mem_univ _⟩)
  change colors.mass (Ycol g) * s.card / 2 ≤ (paletteCount _ _ col : ℝ) at h₁
  have hy : Ycol g ≠ 0 := by cases g <;> decide
  rw [he, mass_other hy] at h₁
  dsimp only [bias] at h₁
  exact_mod_cast (show (t : ℝ)^980 ≤ (s ∩ colorSet J col (Ycol g)).card by
    linarith only [hn', h₁, Nat.cast_nonneg (α := ℝ) s.card])

end
end EG184.Painting

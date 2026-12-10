import Submission.D713GadgetFresh
import Submission.D713GadgetLayout

/-! The base assignment in three layers. At each stage all previously used
groups (on both sides, if the host happens to be bipartite) stay reserved. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace D713.Gadget
open SimpleGraph Function

abbrev Seed := Fin 7 ⊕ Fin 8
abbrev Witness (L : ℕ) := Link L ⊕ Link L
abbrev Stage₁ (L : ℕ) := Seed ⊕ Witness L
abbrev Stage₂ (L : ℕ) := Stage₁ L ⊕ BookID L
abbrev Stage₃ (L : ℕ) := Stage₂ L ⊕ (BookID L × Page L)

/-- A fixed sufficient live-degree threshold; the number of group requests
including all the originally reserved split names. -/
def degreeThreshold (L : ℕ) := Fintype.card (Stage₃ L)

variable {L : ℕ}

private def witnessParent : Witness L → Seed
  | .inl j | .inr j => .inl j.1.1

private def rootPlace : BookID L → Stage₁ L
  | .inl y => .inl (.inr y)
  | .inr j => .inr (.inl j)

private def interiorParent : BookID L × Page L → Stage₂ L
  | (r, .inl _) => .inl (rootPlace r)
  | (r, .inr _) => .inr r

private def place : Group L → Stage₃ L
  | .pt x => .inl (.inl (.inl (.inl x)))
  | .root r => .inl (.inl (rootPlace r))
  | .other j => .inl (.inl (.inr (.inr j)))
  | .mate r => .inl (.inr r)
  | .fresh r p => .inr (r,p)

private def readPlace : Stage₃ L → Group L
  | .inl (.inl (.inl (.inl x))) => .pt x
  | .inl (.inl (.inl (.inr y))) => .root (.inl y)
  | .inl (.inl (.inr (.inl j))) => .root (.inr j)
  | .inl (.inl (.inr (.inr j))) => .other j
  | .inl (.inr r) => .mate r
  | .inr (r,p) => .fresh r p

private theorem place_injective : Injective (place (L := L)) := by
  apply LeftInverse.injective (g := readPlace)
  rintro (x|(y|j)|j|r|⟨r,p⟩) <;> rfl

private theorem point_live (x : Fin 7) : ∃ y : Fin 8, x ∈ side y := by fin_cases x <;> decide
private theorem line_live (y : Fin 8) : ∃ x : Fin 7, x ∈ side y := by fin_cases y <;> decide

open scoped Classical
variable {V : Type*} [Fintype V] {Q : SimpleGraph V}

/-- Realize the split and then the witnesses, the mates, and the one unpaid
interior of each page. No choice at any of these three steps asks for a
common neighbor. In particular square-freeness is not needed for lifting. -/
theorem exists_layout (hd : ∀ x, Q.degree x = 0 ∨ degreeThreshold L ≤ Q.degree x)
    (F : Split.Copy Q) : Nonempty (Layout L Q) := by
  have live (a : Seed) : 0 < Q.degree (F a) := by
    rcases a with x | y
    · obtain ⟨y,hy⟩ := point_live x
      exact (F.toHom.map_adj (split_flag.mpr hy)).degree_pos_left
    · obtain ⟨x,hx⟩ := line_live y
      exact (F.toHom.map_adj (split_flag.mpr hx)).degree_pos_right
  obtain ⟨e₁,keep₁,wit,live₁⟩ := extend_groups hd F.toEmbedding live (witnessParent (L := L))
    (by simp only [degreeThreshold,Stage₃,Stage₂,Stage₁,Fintype.card_sum]; omega)
  obtain ⟨e₂,keep₂,sp,live₂⟩ := extend_groups hd e₁ live₁ (rootPlace (L := L))
    (by simp [degreeThreshold,Stage₃,Stage₂])
  obtain ⟨e₃,keep₃,fr,-⟩ := extend_groups hd e₂ live₂ (interiorParent (L := L))
    (by simp [degreeThreshold,Stage₃])
  let g : Group L ↪ V := ⟨fun n ↦ e₃ (place n), e₃.injective.comp place_injective⟩
  refine ⟨⟨g, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro f
    simpa only [g,Embedding.coeFn_mk,place,rootPlace,keep₃,keep₂,keep₁,Copy.toEmbedding,Copy.toHom_apply] using
      F.toHom.map_adj (split_flag.mpr f.2.2)
  · intro j
    simpa only [g,Embedding.coeFn_mk,place,rootPlace,keep₃,keep₂,keep₁,witnessParent] using wit (.inl j)
  · intro j
    simpa only [g,Embedding.coeFn_mk,place,keep₃,keep₂,keep₁,witnessParent] using wit (.inr j)
  · intro r
    simpa only [g,Embedding.coeFn_mk,place,keep₃,keep₂] using sp r
  · intro r i
    simpa only [g,Embedding.coeFn_mk,place,keep₃,keep₂,interiorParent] using fr (r,.inl i)
  · intro r i
    simpa only [g,Embedding.coeFn_mk,place,keep₃,interiorParent] using fr (r,.inr i)

theorem reverse (hd : ∀ x, Q.degree x = 0 ∨ degreeThreshold L ≤ Q.degree x) (h : Split ⊑ Q) :
    H L ⊑ blow Q (k L) := by
  obtain ⟨F⟩ := h; obtain ⟨T⟩ := exists_layout hd F; exact ⟨T.copy⟩

end D713.Gadget

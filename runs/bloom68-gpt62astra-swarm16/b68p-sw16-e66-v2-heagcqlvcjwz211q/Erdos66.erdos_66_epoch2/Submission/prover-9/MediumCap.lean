import Submission.MediumTransfer
import Submission.FarCount

/-! # Bounding the oriented medium count by live ordered edges -/

namespace Erdos66.World

open Finset Window

variable (G : World) (ω : G.Ω) {n X Y W : ℕ} {E : Finset (Raw × Raw)}

/-- A positional cover `P` and a cover of its context-pair image suffice.
The cap is on the sampled edge, and only needed for valid endpoints. -/
theorem leftMedium_card_le_of_candidate_image {P : Finset ℕ}
    (hP : ∀ x, X ≤ x → x < Y → 0 < x → x < n → G.passes (G.ctx x) x →
      G.passes (G.ctx (n - x)) (n - x) → x ∈ P)
    (hE : P.image (fun x ↦ (G.ctx x, G.ctx (n - x))) ⊆ E)
    (hcap : ∀ e ∈ E, G.layout.valid e.1 → G.layout.valid e.2 →
      G.edge n e.1 e.2 (ω e.1) (ω e.2) ≤ W) :
    (leftMedium (G.A ω) n X Y).card ≤
      W * (E.filter (fun e ↦ (ω e.1).isSome = true ∧ (ω e.2).isSome = true)).card :=
  (G.leftMedium_card_le_candidate ω hP).trans (FarCount.card_realized_le G ω hE hcap)

/-- Pointwise bound for a graph covering all positive, passing summand pairs
with first position in `[X,Y)`. The cover does not depend on `ω`. -/
theorem leftMedium_card_le_of_edge_cover
    (hE : ∀ x, X ≤ x → x < Y → 0 < x → x < n → G.passes (G.ctx x) x →
      G.passes (G.ctx (n - x)) (n - x) → (G.ctx x, G.ctx (n - x)) ∈ E)
    (hcap : ∀ e ∈ E, G.layout.valid e.1 → G.layout.valid e.2 →
      G.edge n e.1 e.2 (ω e.1) (ω e.2) ≤ W) :
    (leftMedium (G.A ω) n X Y).card ≤
      W * (E.filter (fun e ↦ (ω e.1).isSome = true ∧ (ω e.2).isSome = true)).card := by
  refine G.leftMedium_card_le_of_candidate_image ω
    (P := Ico X Y ∩ FarSupport.candidates G n) ?_ ?_ hcap
  · intro x hX hY hx hn hp hq
    exact mem_inter.mpr ⟨mem_Ico.mpr ⟨hX, hY⟩, FarSupport.mem_candidates.mpr ⟨hx, hn, hp, hq⟩⟩
  · apply image_subset_iff.mpr
    simp only [mem_inter, mem_Ico, FarSupport.mem_candidates]
    rintro x ⟨⟨hX, hY⟩, hx, hn, hp, hq⟩
    exact hE x hX hY hx hn hp hq

end Erdos66.World

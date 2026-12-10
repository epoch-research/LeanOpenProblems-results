import Submission.NonFano.Mass

/-! # Heredity of the no-wiring predicate

A (not necessarily induced) graph copy preserves all codegree lower bounds.
Thus the no-wiring class itself is closed under vertex and edge deletions.
-/

namespace NonFano
open SimpleGraph Finset ThickUI

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem codeg_le_of_copy (f : G.Copy H) (x y : V) : codeg G x y ≤ codeg H (f x) (f y) := by
  let A := G.neighborFinset x ∩ G.neighborFinset y
  have hsub : A.map f.toEmbedding ⊆ H.neighborFinset (f x) ∩ H.neighborFinset (f y) := by
    intro z hz; obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
    obtain ⟨hx,hy⟩ := mem_inter.mp hw
    exact mem_inter.mpr ⟨(H.mem_neighborFinset ..).mpr (f.toHom.map_adj ((G.mem_neighborFinset ..).mp hx)),
      (H.mem_neighborFinset ..).mpr (f.toHom.map_adj ((G.mem_neighborFinset ..).mp hy))⟩
  simpa only [A, codeg, card_map] using card_le_card hsub

/-- No-wiring passes to every graph admitting a copy in the host. -/
theorem NoWire.of_copy {t T₀ : ℕ} (h : NoWire t T₀ H) (f : G.Copy H) : NoWire t T₀ G := by
  rintro X ⟨w⟩
  apply h univ
  exact ⟨{ vertex := w.vertex.trans f.toEmbedding
           red_mem := fun _ => mem_univ _
           blue_mem := fun _ => mem_univ _
           rich := fun r b => (w.rich r b).trans (codeg_le_of_copy f ..)
           flag_adj := fun i j => f.toHom.map_adj (w.flag_adj i j)
           anchor_adj := fun i => f.toHom.map_adj (w.anchor_adj i)
           leaf_adj := fun i j => f.toHom.map_adj (w.leaf_adj i j) }⟩

theorem NoWire.of_le {t T₀ : ℕ} {G' : SimpleGraph V} [DecidableRel G'.Adj]
    (h : NoWire t T₀ G) (h' : G' ≤ G) : NoWire t T₀ G' := h.of_copy (.ofLE _ _ h')

end NonFano

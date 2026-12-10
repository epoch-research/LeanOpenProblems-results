import Submission.BipartiteBound
import Submission.DenseAssembly
import Submission.DensePartition

/-! The gray cut is bipartite on the smaller vertex set `E`, not merely in the whole graph. -/

namespace Erdos184
open SimpleGraph Erdos184.Partition DensePartition

namespace DenseAssembly.Pack

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {E : Set (Sym2 V)} {k l : ℕ}

/-- Relax the part budget. -/
theorem weaken (h : Pack G E k) (hl : k ≤ l) : Pack G E l := by
  obtain ⟨D, hgood, hd, hE, hk⟩ := h
  exact ⟨D, hgood, hd, hE, hk.trans hl⟩

/-- Every decomposition of a spanning subgraph gives a pack in the ambient graph. -/
theorem ofLE (hHG : H ≤ G) (hc : CostLE H k) : Pack G H.edgeSet k := by
  have h := ofCostLE (Hom.ofLE hHG) Function.injective_id hc
  simpa using h

end DenseAssembly.Pack

namespace GrayPack
open DenseAssembly

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {C E : Finset V}

/-- Only a bipartite cost bound on the smaller vertex type `E` is needed. -/
theorem of_bip (hCE : C ⊆ E) {b : ℕ}
    (hb : ∀ B : SimpleGraph E, B.IsBipartite → CostLE B (b * E.card)) :
    Pack G (gray G C E).edgeSet (b * E.card) := by
  let B := (gray G C E).induce (↑E : Set V)
  obtain ⟨color, hcolor⟩ := gray_color G C E
  let c : B.Coloring Bool := ⟨color, fun {_ _} h => hcolor _ _ h⟩
  have hbi : B.IsBipartite := by simpa using c.colorable
  let f : B →g G := ⟨Subtype.val, fun {_ _} h => ((gray_adj G C E _ _).mp h).1⟩
  have h := Pack.ofCostLE f Subtype.val_injective (hb B hbi)
  let g : E ↪ V := Function.Embedding.subtype _
  change Pack G (g.sym2Map '' B.edgeSet) (b * E.card) at h
  rw [← edgeSet_map g, show B.map g = gray G C E from gray_map G hCE] at h
  exact h

/-- At most two parts per vertex of the enlarged core, independently of the order of `G`. -/
theorem pack (hCE : C ⊆ E) : Pack G (gray G C E).edgeSet (2 * E.card) := by
  exact of_bip G hCE (fun B hB => by simpa using Partition.costLE_of_isBipartite B hB)

/-- Charge this cost to the core itself using the plateau estimate. -/
theorem pack_budget (hCE : C ⊆ E) {b : ℕ} (hb : E.card ≤ b * C.card) :
    Pack G (gray G C E).edgeSet ((2 * b) * C.card) :=
  (pack G hCE).weaken (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hb)

end GrayPack
end Erdos184

import Submission.SparseGroupsPacking
import Submission.SparseGroupsBounds

/-! # Sparse routing batches

Group short rods by their endpoint classes, color each group by vertex
disjointness, and cap the color classes at the routing width. The diagonal
palettes share the linear budget of the partition. In the crossing chunks
alternating orientations give cyclic alignment, losing at most one edge
per chunk and never increasing any terminal load.
-/

namespace EG.Route

open Filter SparseGroups

universe u

/-- Pack all but linearly many sparse edges into linearly many aligned,
vertex-disjoint batches of the prescribed width. -/
theorem groupStage : GroupStage.{u} := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro V _ U W X F P ps hU hWX hX _ hP hq hm h
  obtain ⟨hg, hcolors, hfull⟩ := budgets hn hq hm
  let g := scale n 0.65
  obtain ⟨cs, part, rows, cost⟩ := chunk_classes h hWX hP g hg
  obtain ⟨F', sub, bs, pack, hbs, hrod, hw, ht, hloss⟩ := pack_chunks h part rows
  have hXn : X.card ≤ n := hU ▸ Finset.card_le_card hX
  have palette : 3*X.card + P.card^2 * (3*scale n 0.79 + 1) ≤ 10*n := by omega
  have hlen : ps.length ≤ F.card := (rods_length ps).trans (by rw [h.partition.length_eq, Finset.length_toList])
  have hcs : cs.length ≤ 11*n := by
    apply Nat.le_of_mul_le_mul_right _ hg
    calc
      cs.length*g ≤ _ := cost
      _ ≤ n*g + (10*n)*g := Nat.add_le_add (hlen.trans hfull) (Nat.mul_le_mul_right g palette)
      _ = (11*n)*g := by ring
  have bound : cs.length ≤ 100*n := by omega
  exact ⟨F', sub, bs, pack, hbs.trans bound, hrod, hw, fun v _ => ht v, hloss.trans bound⟩

end EG.Route

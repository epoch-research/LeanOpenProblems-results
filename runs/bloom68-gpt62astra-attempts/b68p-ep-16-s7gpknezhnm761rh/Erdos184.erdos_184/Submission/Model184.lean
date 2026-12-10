import Submission.GlobalPacking184
import Submission.RouterLayers184

/-! Conversion of a partition by unordered edge sets to actual subgraphs.
For a cycle we take the subgraph of its simple closed walk, so that its
vertices are exactly the vertices of the cycle. -/
namespace EG184
namespace Model
set_option linter.style.openClassical false
open scoped Classical
open SimpleGraph
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

def Good (H : G.Subgraph) : Prop :=
  (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1

theorem on_univ : On G.edgeFinset Finset.univ :=
  fun x y h => ⟨Finset.mem_univ _, Finset.mem_univ _, (mem_edgeFinset.mp h : G.Adj x y).ne⟩

private theorem chain {l : List V} (h : edgeListSet l ⊆ G.edgeFinset) : l.IsChain G.Adj := by
  classical
  induction l using List.twoStepInduction with
  | nil => exact .nil
  | singleton x => exact .singleton x
  | cons_cons a b t _ ih =>
    have hs : insert s(a,b) (edgeListSet (b::t)) ⊆ G.edgeFinset := by
      simpa only [edgeListSet, lineEdges, List.toFinset_cons] using h
    obtain ⟨he,hb⟩ := Finset.insert_subset_iff.mp hs
    exact .cons_cons (mem_edgeFinset.mp he) (ih b hb)

private theorem walk_cycle {x : V} {t : List V} (hn : (x::t).Nodup) (ht : 2 ≤ t.length)
    (h : edgeListSet (x::(t++[x])) ⊆ G.edgeFinset) :
    ∃ p : G.Walk x x, p.IsCycle ∧ p.support = x::(t++[x]) := by
  let l := x::(t++[x])
  have ne : l ≠ [] := by simp [l]
  have hlast : l.getLast ne = x := List.getLast_concat (l := x :: t)
  let p : G.Walk x x := (Walk.ofSupport l ne (chain G h)).copy rfl hlast
  have hs : p.support = l := ((Walk.ofSupport l ne (chain G h)).support_copy rfl hlast).trans
    (Walk.support_ofSupport ne (chain G h))
  have hl : 3 ≤ p.length := by
    have eq := p.length_support
    rw [hs] at eq; simp [l] at eq; omega
  refine ⟨p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨.mk' ?_,hl⟩, hs⟩
  rw [p.support_tail_of_not_nil (fun hn => by have := hn.length_eq_zero; omega), hs]
  change (t ++ [x]).Nodup
  exact (show (t ++ [x]).Perm ([x] ++ t) from List.perm_append_comm).nodup_iff.mpr (by simpa using hn)

private theorem good_cycle {x : V} {p : G.Walk x x} (hp : p.IsCycle) : Good G p.toSubgraph := by
  refine Or.inl ⟨p.toSubgraph_connected.coe, ?_⟩
  intro v
  rw [← card_neighborSet_eq_degree]
  calc Fintype.card (p.toSubgraph.coe.neighborSet v)
      = Fintype.card (p.toSubgraph.neighborSet (v : V)) := Fintype.card_congr (Subgraph.coeNeighborSetEquiv v)
    _ = (p.toSubgraph.neighborSet (v : V)).ncard := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    _ = 2 := hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp v.property)

private theorem coe_card (H : G.Subgraph) : H.coe.edgeFinset.card = H.edgeSet.ncard := by
  calc H.coe.edgeFinset.card = H.coe.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
       _ = (Sym2.map Subtype.val '' H.coe.edgeSet).ncard :=
         (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
       _ = H.edgeSet.ncard := by rw [H.image_coe_edgeSet_coe]

private theorem model_of_piece {B : Finset (Sym2 V)} (hs : B ⊆ G.edgeFinset) (hp : Piece B) :
    ∃ H : G.Subgraph, H.edgeSet = (B : Set (Sym2 V)) ∧ Good G H := by
  rcases hp with ⟨e,rfl⟩ | ⟨x,t,hn,ht,rfl⟩
  · induction e using Sym2.ind with
    | h x y =>
      have hxy : G.Adj x y := mem_edgeFinset.mp (hs (Finset.mem_singleton_self _))
      have he := G.edgeSet_subgraphOfAdj hxy
      refine ⟨_, he.trans (Finset.coe_singleton _).symm, Or.inr ?_⟩
      simp only [coe_card, he, Set.ncard_singleton]
  · obtain ⟨p,hp,hsup⟩ := walk_cycle G hn ht hs
    refine ⟨p.toSubgraph, ?_, good_cycle G hp⟩
    ext e
    rw [Walk.mem_edges_toSubgraph, ← Router.lineEdges_support p, hsup]
    simp [edgeListSet]

/-- Realize all the pieces of an edge-list partition, with no increase in cost. -/
theorem decompose {L : List (Finset (Sym2 V))} (hp : Packing L G.edgeFinset) (hu : used L = G.edgeFinset) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, Good G H) ∧ IsDecomposition G D ∧ D.card ≤ L.length := by
  classical
  choose H hE hG using fun i : Fin L.length =>
    model_of_piece G (hp.sub _ (L.get_mem i)) (hp.piece _ (L.get_mem i))
  let D := Finset.univ.image H
  have mem {Q : G.Subgraph} : Q ∈ D ↔ ∃ i, H i = Q := by simp [D]
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro Q hQ; obtain ⟨i,rfl⟩ := mem.mp hQ; exact hG i
  · intro Q hQ R hR hne
    obtain ⟨i,rfl⟩ := mem.mp hQ; obtain ⟨j,rfl⟩ := mem.mp hR
    change Disjoint (H i).edgeSet (H j).edgeSet
    rw [hE, hE, Finset.disjoint_coe]
    rcases lt_or_gt_of_ne (ne_of_apply_ne H hne) with h | h
    · exact List.pairwise_iff_get.mp hp.disj i j h
    · exact (List.pairwise_iff_get.mp hp.disj j i h).symm
  · apply Set.Subset.antisymm (Set.iUnion₂_subset fun H _ => H.edgeSet_subset)
    intro e he
    obtain ⟨B,hB,heB⟩ := Global.mem_used.mp (hu ▸ mem_edgeFinset.mpr he)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hB
    exact Set.mem_iUnion₂.mpr ⟨H i,mem.mpr ⟨i,rfl⟩,hE i ▸ heB⟩
  · exact Finset.card_image_le.trans (by simp)

end Model
end EG184

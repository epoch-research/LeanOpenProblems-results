import Submission.RouteStitch
import Submission.PortAllocate
import Submission.PortCleanup

/-! # Closing all preprocessed port batches

The exact cover of the internal edge set places every demand vertex in the marked
set. After routing, every connector edge has an unmarked endpoint, so the solved
prefix and routed cycles are disjoint. A single bipartite cleanup covers the cut.
-/

namespace EG184
open SimpleGraph

/-- Pack all edges incident with `B`, charging at most one cycle per batch and two
pieces per ambient vertex in addition to the already solved prefix. -/
theorem close_port_batches {V X : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableEq (Sym2 V)]
    (B : Finset V) (D : List (List (Demand G))) {r : ℕ} {lab : V → X}
    (oracle : PortOracle r G B lab) (bip : BipOracle G) (hr : 10 ≤ r)
    (hP : DemandPack D.flatten)
    (hdis : ∀ b ∈ D, DisjointBatch b) (hcyc : ∀ b ∈ D, LabelCycle lab b)
    (hsize : D.flatten.length ≤ r ^ 1018) (hcap : ∀ b ∈ D, b.length ≤ r ^ 245)
    (hload : ∀ v ∈ B, portLoad D.flatten v ≤ r ^ 611)
    (pre : List (Piece G)) (hp : IsPack pre) (hpre : Disjoint (covered pre) (demandCover D.flatten))
    (hBB : covered pre ∪ demandCover D.flatten = insideEdges G.edgeFinset B) :
    ∃ N : List (Piece G), IsPack N ∧ (∀ u ∈ B, ∀ v, G.Adj u v → s(u,v) ∈ covered N) ∧
      N.length ≤ pre.length + D.length + 2 * Fintype.card V := by
  -- Every vertex of a nonempty path is incident to one of its edges.
  have hB (p : Demand G) (hp : p ∈ D.flatten) : p.verts ⊆ B := by
    intro v hv
    obtain ⟨e, he, hv⟩ := p.mem_verts_iff.mp hv
    have hdem := mem_demandCover.mpr ⟨p, hp, he⟩
    have hin : e ∈ insideEdges G.edgeFinset B := hBB ▸ Finset.mem_union_right _ hdem
    simp only [insideEdges, Finset.mem_filter] at hin
    exact hin.2 v hv
  obtain ⟨paths, hpath, hedges, hslotSep⟩ := allocate_ports oracle hr (ReqIx.slot (D := D))
    ReqIx.src ReqIx.dst (ReqIx.endpoints hB hdis hcyc) (by rwa [ReqIx.card])
    (by intro q; rw [ReqIx.card_slot]; exact hcap _ (ReqIx.slot_mem q))
    (fun v hv => (ReqIx.load_le v).trans (Nat.mul_le_mul_left 2 (hload v hv)))
  obtain ⟨L, hL, hc, hn, hout⟩ := routed_batches_to_pack G B D hB hP hdis paths hpath hedges hslotSep
  have routed (e : Sym2 V) : e ∈ covered L ↔ e ∈ demandCover D.flatten ∨
      ∃ q : ReqIx D, e ∈ (paths q).edges := by
    simp only [hc, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
  have hsep : Disjoint (covered pre) (covered L) := by
    refine Finset.disjoint_left.mpr fun {e} he heL => ?_
    obtain hd | ⟨q, hq⟩ := (routed e).mp heL
    · exact Finset.disjoint_left.mp hpre he hd
    · obtain ⟨v, hve, hvB⟩ := hout q e hq
      have hin : e ∈ insideEdges G.edgeFinset B := hBB ▸ Finset.mem_union_left _ he
      simp only [insideEdges, Finset.mem_filter] at hin
      exact hvB (hin.2 v hve)
  have hdem : demandCover D.flatten ⊆ covered L := fun e he => (routed e).mpr (.inl he)
  obtain ⟨N, hpN, hinc, hlen⟩ := port_cleanup_glue G bip B pre L hp hL hsep hBB hdem
    (fun u hu v hv ha => mem_insideEdges.mpr ⟨mem_edgeFinset.mpr (G.mem_edgeSet.mpr ha), hu, hv⟩)
  exact ⟨N, hpN, hinc, by omega⟩

end EG184

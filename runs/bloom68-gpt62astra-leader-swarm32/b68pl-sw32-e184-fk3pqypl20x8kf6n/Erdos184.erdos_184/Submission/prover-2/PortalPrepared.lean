import Submission.PortalInvocation
import Submission.DenseWire
import Submission.DensePortal
import Submission.DenseAssembly

/-! # Concrete portal demands of an optimal recursive decomposition

The `Prepared` certificate is constructed before bulk and spoke paths are routed. Its `finish`
field turns any suitable joint routing restricted to the spoke family into a pack in the ambient
graph, using exactly the real wire edges and the supplied paths. It includes the case of nil
routes (two distinct portal incidences may be represented by the same core tip).
-/

open SimpleGraph Erdos184.Partition
open scoped Classical

namespace Erdos184.PortalPrep
open PortalPair DensePartition DensePortal DenseAssembly
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {C E H : Finset V} (B : Single (links G C E H))

/-- The real links of the optimal reduced graph: all exterior edges and the unpaired spokes. -/
abbrev wire : Set (Sym2 V) := Sym2.map (splitVert C H) '' (sumGraph (ordinarySub G C E H) B.spoke).edgeSet

structure Prepared (d : ℕ) where
  count : ℕ
  count_le : count ≤ Fintype.card V
  src : Fin count → V
  dst : Fin count → V
  src_core (i : Fin count) : src i ∈ C \ H
  dst_core (i : Fin count) : dst i ∈ C \ H
  load (v : V) : (Finset.univ.filter (fun i ↦ v = src i)).card +
      (Finset.univ.filter (fun i ↦ v = dst i)).card ≤ d
  finish (p : ∀ i, G.Walk (src i) (dst i)) (simple : ∀ i, (p i).IsPath)
      (inside : ∀ i x, x ∈ (p i).support → x ∈ C \ H)
      (disj : Pairwise fun i j ↦ Disjoint (p i).edgeSet (p j).edgeSet) :
      Pack G (wire G B ∪ ⋃ i, (p i).edgeSet) (best (compressed G B))

/-- Prepare all single-portal queries at once from a least-cost decomposition of the reduced
simple graph. `hcap` is also applicable to the bulk-endpoint estimates. -/
theorem preparePortal (hCE : C ⊆ E) {d : ℕ}
    (hcap : ∀ b, ((links G C E H).filter (fun e => e.2 = b)).card ≤ d) :
    Nonempty (Prepared G B d) := by
  classical
  let f := realization G B
  obtain ⟨m,inc,lift⟩ := f.invokePortal (costLE_best (compressed G B))
  obtain ⟨hc,hf⟩ := portal_caps G B inc d hcap
  have htip (i : Fin m × Bool) : f.tip (inc i).val ∈ C \ H :=
    (proj_eq_hub G B).1 ((f.proj_tip _).trans (inc i).2)
  refine ⟨{ count := m, count_le := hc, src := fun i ↦ f.tip (inc (i,false)).val,
            dst := fun i ↦ f.tip (inc (i,true)).val, src_core := fun i ↦ htip (i,false),
            dst_core := fun i ↦ htip (i,true), load := ?_, finish := ?_ }⟩
  · intro v
    simpa only [eq_comm (a:=v)] using hf v
  · intro p hs hi hd
    obtain ⟨K,hE,hK⟩ := lift p hs (fun i x hx ↦ (proj_eq_hub G B).2 (hi i x hx)) hd
    have hKG : K ≤ G := by
      apply edgeSet_subset_edgeSet.mp
      rw [hE]
      apply Set.union_subset
      · rintro _ ⟨e,rfl⟩
        exact f.edge_mem e
      · apply Set.iUnion_subset
        intro i e he
        exact (p i).edges_subset_edgeSet he
    have hp := Pack.ofCostLE (Hom.ofLE hKG) Function.injective_id hK
    change Pack G (Sym2.map id '' K.edgeSet) _ at hp
    simp only [Sym2.map_id,Set.image_id_eq] at hp
    have heq : f.linkSet = wire G B :=
      (linkSet_eq G B hCE).trans (wire_edge_image G hCE B.spoke).symm
    rwa [hE, heq] at hp

end Erdos184.PortalPrep

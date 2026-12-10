import FormalConjecturesUtil

/-! # Assembling an exact finite edge partition of cycle-walks and single darts -/
namespace Erdos184.Portal
open SimpleGraph

variable {V I : Type*} {G K : SimpleGraph V}

inductive Trace (G : SimpleGraph V) | single (d : G.Dart) | loop (c : Cycle G)

namespace Trace

def edgeSet : Trace G → Set (Sym2 V)
  | .single d => {d.edge}
  | .loop c => c.walk.edgeSet

def part : Trace G → G.Subgraph
  | .single d => G.subgraphOfAdj d.adj
  | .loop c => c.walk.toSubgraph

@[simp] lemma part_edges (p : Trace G) : p.part.edgeSet = p.edgeSet := by
  cases p with
  | single d => exact edgeSet_subgraphOfAdj d.adj
  | loop c => exact Walk.edgeSet_toSubgraph _

lemma edgeSet_sub (p : Trace G) : p.edgeSet ⊆ G.edgeSet := p.part_edges ▸ p.part.edgeSet_subset

open scoped Classical in
lemma good [Fintype V] (p : Trace G) :
    (p.part.coe.Connected ∧ p.part.coe.IsRegularOfDegree 2) ∨ p.part.coe.edgeFinset.card = 1 := by
  classical
  cases p with
  | loop c =>
    refine Or.inl ⟨c.walk.toSubgraph_connected.coe,fun v ↦ ?_⟩
    rw [Subgraph.coe_degree, Subgraph.degree, ← Nat.card_eq_fintype_card]
    exact c.isCycle.ncard_neighborSet_toSubgraph_eq_two (c.walk.mem_verts_toSubgraph.mp v.2)
  | single d =>
    right
    rw [edgeFinset_card, ← Nat.card_eq_fintype_card]
    change ((G.subgraphOfAdj d.adj).coe.edgeSet).ncard = 1
    rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      Subgraph.image_coe_edgeSet_coe, edgeSet_subgraphOfAdj, Set.ncard_singleton]

/-- Transfer a trace to a new ambient graph containing all its edges. -/
def transfer (K : SimpleGraph V) : (p : Trace G) → p.edgeSet ⊆ K.edgeSet → Trace K
  | .single d, h => .single ⟨d.toProd, h (Set.mem_singleton _)⟩
  | .loop c, h => .loop ⟨c.base, c.walk.transfer K (fun _ he ↦ h he), c.isCycle.transfer _⟩

@[simp] lemma transfer_edges (p : Trace G) (h : p.edgeSet ⊆ K.edgeSet) :
    (p.transfer K h).edgeSet = p.edgeSet := by
  cases p with | single _ => rfl | loop c => exact c.walk.edgeSet_transfer _

open scoped Classical in
lemma assemble [Fintype V] [Fintype I] (p : I → Trace G) (K : SimpleGraph V)
    (hdis : Pairwise fun i j ↦ Disjoint (p i).edgeSet (p j).edgeSet)
    (hcov : (⋃ i, (p i).edgeSet) = K.edgeSet) :
    ∃ D : Finset K.Subgraph,
      (∀ S ∈ D, (S.coe.Connected ∧ S.coe.IsRegularOfDegree 2) ∨ S.coe.edgeFinset.card = 1) ∧
        IsDecomposition K D ∧ D.card ≤ Fintype.card I := by
  classical
  have hi (i : I) : (p i).edgeSet ⊆ K.edgeSet := by
    rw [← hcov]; exact Set.subset_iUnion (fun i ↦ (p i).edgeSet) i
  let f := fun i ↦ ((p i).transfer K (hi i)).part
  use Finset.univ.image f
  constructor
  · intro S hS
    obtain ⟨i, _,rfl⟩ := Finset.mem_image.mp hS
    exact ((p i).transfer K _).good
  refine ⟨⟨?_,?_⟩, by simpa using Finset.card_image_le (s := Finset.univ) (f := f)⟩
  · intro A hA B hB hab
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hB
    simpa [f,Function.onFun] using hdis (ne_of_apply_ne f hab)
  · simpa [f] using hcov

end Trace
end Erdos184.Portal

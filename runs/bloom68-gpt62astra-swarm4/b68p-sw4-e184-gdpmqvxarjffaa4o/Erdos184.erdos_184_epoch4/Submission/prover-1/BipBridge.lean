import Submission.Winding
import Submission.Retirement
import Submission.Even

/-!
# A linear cycle-and-edge decomposition for every finite bipartite graph

Winding partitions an even bipartite graph into at most one simple cycle per vertex.
Take a maximal even subgraph and use one singleton piece for each edge of the forest left over.
-/

open SimpleGraph

namespace Erdos184

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

open scoped Classical in
/-- Use the cycle's actual vertices: the spanning graph could have isolated vertices. -/
theorem good_cycle_toSubgraph {v : V} {p : G.Walk v v} (hp : p.IsCycle) : Good p.toSubgraph.coe := by
  refine Or.inl ⟨p.toSubgraph_connected.coe, fun x ↦ ?_⟩
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp x.property)

open scoped Classical in
/-- Every graph can be paid for by taking its edges one at a time. -/
theorem costLE_single_edges (G : SimpleGraph V) : CostLE G G.edgeFinset.card := by
  classical
  have single (e : G.edgeSet) : ∃ H : G.Subgraph, H.edgeSet = {e.val} := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ x y => exact ⟨G.subgraphOfAdj he, G.edgeSet_subgraphOfAdj he⟩
  choose P hP using single
  let S := Finset.univ.image P
  have mem (H : G.Subgraph) : H ∈ S ↔ ∃ e, P e = H := by simp [S]
  refine ⟨S, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans G.edgeSet_univ_card.le⟩
  · intro H hH
    obtain ⟨e, rfl⟩ := (mem H).mp hH
    let H := P e
    refine Or.inr ?_
    change H.coe.edgeFinset.card = 1
    rw [← H.coe.card_edgeSet, Set.fintypeCard_eq_ncard]
    calc
      _ = (Sym2.map ((↑) : H.verts → V) '' H.coe.edgeSet).ncard :=
        (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
      _ = 1 := by rw [H.image_coe_edgeSet_coe, hP, Set.ncard_singleton]
  · intro A hA B hB hAB
    obtain ⟨e, rfl⟩ := (mem A).mp hA
    obtain ⟨f, rfl⟩ := (mem B).mp hB
    change Disjoint (P e).edgeSet (P f).edgeSet
    rw [hP, hP, Set.disjoint_singleton]
    exact fun hef ↦ hAB (congrArg P (Subtype.ext hef))
  · ext e
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨H, _, h⟩; exact H.edgeSet_subset h
    · intro he
      exact ⟨P ⟨e, he⟩, (mem _).mpr ⟨_, rfl⟩, by simp [hP]⟩

open scoped Classical in
/-- A bipartite even subgraph costs at most the number of ambient vertices. -/
theorem costLE_bipartite_even (G : SimpleGraph V) (he : ∀ v, Even (G.degree v))
    (φ : V → Bool) (hφ : ∀ ⦃x y⦄, G.Adj x y → φ x ≠ φ y) : CostLE G (Fintype.card V) := by
  obtain ⟨S, hS, hcycles, hcard⟩ := CirclePack.bipartite_even_linear G he φ hφ
  refine ⟨S, ?_, hS, hcard⟩
  intro H hH
  obtain ⟨v, p, hp, rfl⟩ := hcycles H hH
  exact good_cycle_toSubgraph hp

/-- Every finite bipartite graph decomposes into at most `2 * |V|` cycles or single edges. -/
theorem bipartiteBound_two : BipartiteBound.{u} 2 := by
  classical
  intro V _ G φ hφ
  obtain ⟨E, hEG, he, hforest⟩ := exists_even_subgraph_acyclic (G := G)
  have hE := costLE_bipartite_even E he φ (fun {_ _} e ↦ hφ (hEG e))
  have hR := (costLE_single_edges (G \ E)).mono (acyclic_edge_card_le hforest)
  simpa only [two_mul] using hE.add_sdiff hR hEG

end Erdos184

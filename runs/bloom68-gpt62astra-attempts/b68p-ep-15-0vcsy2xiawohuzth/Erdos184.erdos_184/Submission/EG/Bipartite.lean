import Submission.EG.InitLowTurns
import Submission.EG.Split
import Submission.EG.Bridge
import Submission.EG.Forest

/-! # Linear cycle and single-edge partitions for bipartite graphs -/

open SimpleGraph
open scoped Classical
namespace Research184

theorem even_bipartite_partition {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hb : G.IsBipartite) (he : ∀ v, Even (G.degree v)) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      IsDecomposition G D ∧ D.card ≤ Fintype.card V := by
  let : LinearOrder V := linearOrderOfSTO WellOrderingRel
  obtain ⟨o, π₀, hp₀, hturn⟩ := low_turns G he
  obtain ⟨c⟩ := hb
  have hcol e : finTwoEquiv (c (o.src e)) ≠ finTwoEquiv (c (o.dst e)) := by
    apply finTwoEquiv.injective.ne
    apply c.valid
    exact G.mem_edgeSet.mp ((o.edge_eq e) ▸ e.property)
  obtain ⟨π, hp, hs, hn⟩ := bip_simple_orbits G o (fun v => finTwoEquiv (c v)) hcol π₀ hp₀
  obtain ⟨D, hD, hd, hc⟩ := partition_of_simpleOrbits G o π hp hs
  exact ⟨D, hD, hd, hc.trans (hn.trans hturn)⟩

theorem bipartite_partition {V : Type*} [Fintype V] (G : SimpleGraph V) (hb : G.IsBipartite) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ 2 * Fintype.card V := by
  simpa only [two_mul] using partition_of_even_spanning_bound (·.IsBipartite)
    (fun {_ _} h => Colorable.mono_left h) (Fintype.card V) (fun E => even_bipartite_partition E) G hb

end Research184

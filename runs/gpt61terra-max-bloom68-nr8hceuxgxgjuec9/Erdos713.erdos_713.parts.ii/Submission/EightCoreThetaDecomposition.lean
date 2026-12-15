import Submission.EightCoreThetaColor

/-!
# Bounded-codegree decomposition of a theta-free graph

Color each neighborhood's heavy-codegree graph with three colors. Label every
edge by the color seen at each end, ordered according to a bipartition. The
nine edge classes retain only codegree-at-most-seven pairs on both sides.
-/
open SimpleGraph
open scoped BigOperators
namespace Erdos713EightCoreTheta
open Erdos713EightCore

/-- Choose one proper coloring of the heavy graph on each neighborhood. -/
noncomputable def neighborhoodColor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hfree : Theta333.Free G) (v : V) :
    G.neighborSet v → Fin 3 :=
  Classical.choose (neighborhood_heavy_three_color G hbip hfree v)

open scoped Classical in
theorem neighborhoodColor_valid {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hfree : Theta333.Free G) (v : V)
    (a b : G.neighborSet v)
    (hab : (Erdos713ThreeSide.heavyGraph G 0).Adj a.val b.val) :
    neighborhoodColor G hbip hfree v a ≠ neighborhoodColor G hbip hfree v b :=
  Classical.choose_spec (neighborhood_heavy_three_color G hbip hfree v) a b hab

open scoped Classical in
/-- Extend each neighborhood color to a total function on vertex pairs. -/
noncomputable def colorAt {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hfree : Theta333.Free G) (v u : V) : Fin 3 :=
  if h : G.Adj v u then neighborhoodColor G hbip hfree v ⟨u, h⟩ else 0

open scoped Classical in
/-- A heavy pair appearing in a neighborhood receives distinct colors there. -/
theorem colorAt_ne_of_heavy {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hfree : Theta333.Free G) {u w v : V}
    (hvu : G.Adj v u) (hvw : G.Adj v w)
    (huw : (Erdos713ThreeSide.heavyGraph G 0).Adj u w) :
    colorAt G hbip hfree v u ≠ colorAt G hbip hfree v w := by
  classical
  simp only [colorAt, dif_pos hvu, dif_pos hvw]
  exact neighborhoodColor_valid G hbip hfree v ⟨u, hvu⟩ ⟨w, hvw⟩ huw

open scoped Classical in
/-- The color class `(i,j)` of the graph's edges, where the first local
    color is read at the right endpoint and the second at the left. -/
noncomputable def piece {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hfree : Theta333.Free G) (s : Set V) (i j : Fin 3) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧
    ((u ∈ s ∧ colorAt G hbip hfree v u = i ∧ colorAt G hbip hfree u v = j) ∨
     (v ∈ s ∧ colorAt G hbip hfree u v = i ∧ colorAt G hbip hfree v u = j))
  symm.symm := by
    intro u v h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl := by
    intro u h
    exact G.irrefl h.1

theorem piece_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hfree : Theta333.Free G) (s : Set V) (i j : Fin 3) :
    piece G hbip hfree s i j ≤ G := fun _ _ h => h.1

/-- When endpoints are in the indicated order, membership in a color class
    fixes exactly the two endpoint colors. -/
theorem piece_adj_left {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hfree : Theta333.Free G) (s : Set V) (i j : Fin 3)
    {u v : V} (hu : u ∈ s) (hv : v ∈ sᶜ) :
    (piece G hbip hfree s i j).Adj u v ↔
      G.Adj u v ∧ colorAt G hbip hfree v u = i ∧ colorAt G hbip hfree u v = j := by
  simp [piece, hu, (show v ∉ s from hv)]

open scoped Classical in
/-- Every original edge belongs to one of the nine edge classes. -/
theorem piece_edge_cover {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Set V) (hparts : G.IsBipartiteWith s sᶜ) (hfree : Theta333.Free G) :
    G.edgeFinset ⊆ (Finset.univ : Finset (Fin 3 × Fin 3)).biUnion
      (fun p => (piece G hparts.isBipartite hfree s p.1 p.2).edgeFinset) := by
  classical
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : G.Adj u v := by simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
    rcases hparts.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · refine Finset.mem_biUnion.mpr ⟨(colorAt G hparts.isBipartite hfree v u,
          colorAt G hparts.isBipartite hfree u v), Finset.mem_univ _, ?_⟩
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨huv, Or.inl ⟨hu, rfl, rfl⟩⟩
    · refine Finset.mem_biUnion.mpr ⟨(colorAt G hparts.isBipartite hfree u v,
          colorAt G hparts.isBipartite hfree v u), Finset.mem_univ _, ?_⟩
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨huv, Or.inr ⟨hv, rfl, rfl⟩⟩

open scoped Classical in
/-- The nine pieces cover the edge count. -/
theorem edge_count_le_sum_pieces {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Set V) (hparts : G.IsBipartiteWith s sᶜ) (hfree : Theta333.Free G) :
    G.edgeFinset.card ≤ ∑ p : Fin 3 × Fin 3,
      (piece G hparts.isBipartite hfree s p.1 p.2).edgeFinset.card := by
  classical
  exact (Finset.card_le_card (piece_edge_cover G s hparts hfree)).trans Finset.card_biUnion_le

open scoped Classical in
/-- Each color class has at most seven common neighbors for any distinct
    vertex pair, on either side of the bipartition. -/
theorem piece_codegree_le_seven {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Set V) (hparts : G.IsBipartiteWith s sᶜ) (hfree : Theta333.Free G)
    (i j : Fin 3) {u w : V} (huw : u ≠ w) :
    (Erdos713SixVertex.commonNeighbors (piece G hparts.isBipartite hfree s i j) u w).card ≤ 7 := by
  classical
  let H := piece G hparts.isBipartite hfree s i j
  change (Erdos713SixVertex.commonNeighbors H u w).card ≤ 7
  have hsub : Erdos713SixVertex.commonNeighbors H u w ⊆
      Erdos713SixVertex.commonNeighbors G u w := by
    intro z hz
    have hz' := (Erdos713SixVertex.mem_commonNeighbors H).mp hz
    exact (Erdos713SixVertex.mem_commonNeighbors G).mpr ⟨hz'.1.1, hz'.2.1⟩
  by_cases hsmall : (Erdos713SixVertex.commonNeighbors G u w).card < 8
  · have h := Finset.card_le_card hsub
    omega
  · have hlarge : 8 ≤ (Erdos713ThreeSide.commonNeighbors G u w).card := by
      change 8 ≤ (Erdos713SixVertex.commonNeighbors G u w).card
      omega
    have hheavy : (Erdos713ThreeSide.heavyGraph G 0).Adj u w := by
      apply (Erdos713ThreeSide.heavyGraph_adj G 0).mpr
      exact ⟨huw, by simpa only [Erdos713ThreeSide.threshold, Nat.mul_zero, add_zero] using hlarge⟩
    by_contra hbad
    have hpos : 0 < (Erdos713SixVertex.commonNeighbors H u w).card := by omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    have hz' := (Erdos713SixVertex.mem_commonNeighbors H).mp hz
    have huG : G.Adj u z := hz'.1.1
    have hwG : G.Adj w z := hz'.2.1
    have hproper := colorAt_ne_of_heavy G hparts.isBipartite hfree huG.symm hwG.symm hheavy
    rcases hparts.mem_of_adj huG with ⟨hu, hzside⟩ | ⟨hu, hzside⟩
    · rcases hparts.mem_of_adj hwG with ⟨hw, _⟩ | ⟨_, hzs⟩
      · have hc1 := (piece_adj_left G hparts.isBipartite hfree s i j hu hzside).mp hz'.1
        have hc2 := (piece_adj_left G hparts.isBipartite hfree s i j hw hzside).mp hz'.2
        exact hproper (hc1.2.1.trans hc2.2.1.symm)
      · exact hzside hzs
    · rcases hparts.mem_of_adj hwG with ⟨_, hzc⟩ | ⟨hw, _⟩
      · exact hzc hzside
      · have hc1 := (piece_adj_left G hparts.isBipartite hfree s i j hzside hu).mp hz'.1.symm
        have hc2 := (piece_adj_left G hparts.isBipartite hfree s i j hzside hw).mp hz'.2.symm
        exact hproper (hc1.2.2.trans hc2.2.2.symm)

#print axioms colorAt_ne_of_heavy
#print axioms piece_edge_cover
#print axioms edge_count_le_sum_pieces
#print axioms piece_codegree_le_seven
end Erdos713EightCoreTheta

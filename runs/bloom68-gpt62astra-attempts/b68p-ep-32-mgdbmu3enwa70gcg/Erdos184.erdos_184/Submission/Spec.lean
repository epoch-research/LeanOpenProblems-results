import FormalConjecturesUtil
import Submission.Isolation

/-!
# Erdős Problem 184

*References:*
- [erdosproblems.com/184](https://www.erdosproblems.com/184)
- [BM22] Bucić, M. and Montgomery, R., Towards the Erdős-Gallai Cycle Decomposition Conjecture.
  arXiv:2211.07689 (2022).
- [CFS14] Conlon, David and Fox, Jacob and Sudakov, Benny, Cycle packing. Random Structures
  Algorithms (2014), 608-626.
- [EGP66] Erdős, Paul and Goodman, A. W. and Pósa, Lajos, The representation of a graph by set
  intersections. Canadian J. Math. (1966), 106-112.
- [Er71] Erdős, P., Some unsolved problems in graph theory and combinatorial analysis. Combinatorial
  Mathematics and its Applications (Proc. Conf., Oxford, 1969) (1971), 97-109.
-/

open Filter SimpleGraph

namespace Erdos184

/--
A graph $H$ is a cycle or an edge if it is connected and 2-regular, or if it has exactly one edge.
-/
def IsCycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open scoped Classical in
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

open scoped Classical in
private theorem allowed_of_ordinary {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (h : Erdos184Audit.OrdinaryPiece H) : IsCycleOrEdge H.coe := by
  rcases h with ⟨v,p,hp,rfl⟩ | ⟨a,b,h,rfl⟩
  · left
    refine ⟨p.toSubgraph_connected.coe, fun w => ?_⟩
    rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard,
      ← Nat.card_coe_set_eq, Nat.card_congr (Subgraph.coeNeighborSetEquiv w), Nat.card_coe_set_eq]
    exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp w.prop)
  · right
    let J := G.subgraphOfAdj h
    calc
      J.coe.edgeFinset.card = J.coe.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
      _ = (Sym2.map (fun x : J.verts => (x : V)) '' J.coe.edgeSet).ncard :=
        (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
      _ = J.edgeSet.ncard := by rw [J.image_coe_edgeSet_coe]
      _ = 1 := by simp [J, edgeSet_subgraphOfAdj h]

open scoped Classical in
/--
Any graph on $n$ vertices can be decomposed into $O(n)$ many edge-disjoint cycles and edges.
-/
theorem erdos_184 :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ (D : Finset G.Subgraph),
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
        IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨K, hK⟩ := Weighted184.ordinary
  refine ⟨fun n : ℕ ↦ (K : ℝ) * n,
    (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).const_mul_left (K : ℝ), ?_⟩
  intro V _ _ G
  obtain ⟨D, hp, hc, hcard⟩ := hK G
  refine ⟨D, fun H hH ↦ allowed_of_ordinary H (hp H hH),
    (Erdos184Audit.decomposition_iff_exactCover G D).mpr hc, ?_⟩
  change (D.card : ℝ) ≤ (K : ℝ) * (Fintype.card V : ℝ)
  exact_mod_cast hcard

end Erdos184

theorem Erdos184.erdos_184.disproof : ¬ (type_of% @Erdos184.erdos_184) := sorry

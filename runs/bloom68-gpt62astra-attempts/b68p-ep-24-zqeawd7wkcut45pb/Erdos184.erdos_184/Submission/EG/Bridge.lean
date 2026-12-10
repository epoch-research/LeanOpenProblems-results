import Submission.EG.Defs
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition

/-! # From labelled edge partitions to subgraph decompositions

Injectively label the vertices by naturals. Each atom of a cover of the labelled edges
lifts to a subgraph of the original graph, with exactly the prescribed edges. The `bind`
equality in `Cover` supplies both coverage and disjointness.
-/

namespace EG
open SimpleGraph Filter Asymptotics
open scoped Classical

namespace Bridge

/-- The target piece condition, stated here to keep the bridge independent of the conjecture. -/
def IsCycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

section Walks
variable {V : Type*} (G : SimpleGraph V) (ι : V ↪ ℕ)

/-- Lift a vertex word starting at the label of `u`, retaining both its vertices and its edges. -/
private theorem liftLine (u : V) (t : List ℕ)
    (h : ∀ e ∈ line (ι u :: t), e ∈ (G.map ι).edgeSet) :
    ∃ v : V, ∃ p : G.Walk u v, p.support.map ι = ι u :: t ∧
      p.edges.map ι.sym2Map = line (ι u :: t) := by
  induction t generalizing u with
  | nil => exact ⟨u, .nil, rfl, rfl⟩
  | cons y ys ih =>
    have hxy : (G.map ι).Adj (ι u) y := h _ (.head _)
    obtain ⟨a, b, hab, ha, rfl⟩ := (map_adj ι G _ _).mp hxy
    obtain rfl := ι.injective ha
    obtain ⟨v, p, hs, he⟩ := ih b (fun e hm => h e (.tail _ hm))
    refine ⟨v, p.cons hab, by simp [hs], ?_⟩
    simp [he, line]

/-- Closing a simple cyclic word gives a genuine `Walk.IsCycle`. In particular the
length-three hypothesis excludes the two-edge backtrack. -/
private theorem liftRing {l : List ℕ} (hn : l.Nodup) (h₃ : 3 ≤ l.length)
    (h : ∀ e ∈ ring l, e ∈ (G.map ι).edgeSet) :
    ∃ u : V, ∃ p : G.Walk u u, p.IsCycle ∧ p.edges.map ι.sym2Map = ring l := by
  match l with
  | [] | [_] => simp at h₃
  | x :: y :: ys =>
    have hxy : (G.map ι).Adj x y := h _ (.head _)
    obtain ⟨u, _, _, rfl, _⟩ := (map_adj ι G _ _).mp hxy
    obtain ⟨v, p, hs, he⟩ := liftLine G ι u ((y :: ys) ++ [ι u]) h
    change p.support.map ι = (ι u :: y :: ys) ++ [ι u] at hs
    have hv : ι v = ι u := by
      simpa only [List.getLast?_map, List.getLast?_eq_some_getLast p.support_ne_nil,
        Walk.getLast_support, Option.map_some, List.getLast?_concat, Option.some.injEq]
        using congrArg List.getLast? hs
    have hvu := ι.injective hv
    subst v
    have hlen : 3 ≤ p.length := by
      have hl := congrArg List.length hs
      simp only [List.length_map, Walk.length_support, List.length_append,
        List.length_cons, List.length_nil] at hl h₃
      omega
    refine ⟨_, p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hlen⟩, he⟩
    apply Walk.IsPath.mk'
    rw [Walk.support_tail_of_not_nil _ (Walk.not_nil_iff_lt_length.mpr (by omega))]
    apply List.Nodup.of_map ι
    rw [List.map_tail, hs]
    change ((y :: ys) ++ [ι u]).Nodup
    rw [List.nodup_append_comm]
    exact hn
end Walks

section Pieces
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem cyclePiece {u : V} (p : G.Walk u u) (hp : p.IsCycle) :
    IsCycleOrEdge p.toSubgraph.coe := by
  refine .inl ⟨p.toSubgraph_connected.coe, ?_⟩
  intro x
  have d : p.toSubgraph.coe.degree x = 2 := calc
    p.toSubgraph.coe.degree x = Fintype.card (p.toSubgraph.coe.neighborSet x) :=
      (card_neighborSet_eq_degree ..).symm
    _ = Fintype.card (p.toSubgraph.neighborSet x.val) :=
      Fintype.card_congr (Subgraph.coeNeighborSetEquiv x)
    _ = (p.toSubgraph.neighborSet x.val).ncard := Set.fintypeCard_eq_ncard _
    _ = 2 := hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp x.2)
  convert! d

private theorem ambientEdgeCard (H : G.Subgraph) : H.coe.edgeFinset.card = H.edgeSet.ncard := by
  calc H.coe.edgeFinset.card = H.coe.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
       _ = (Sym2.map Subtype.val '' H.coe.edgeSet).ncard :=
         (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
       _ = H.edgeSet.ncard := by rw [H.image_coe_edgeSet_coe]

/-- The representative has the required graph type on its own vertices and the correct
membership predicate on the *ambient* edges. -/
private theorem liftAtom (ι : V ↪ ℕ) {P : Edges} (ha : Atom P)
    (h : ∀ e ∈ P, e ∈ (G.map ι).edgeSet) :
    ∃ H : G.Subgraph, IsCycleOrEdge H.coe ∧ ∀ e, e ∈ H.edgeSet ↔ ι.sym2Map e ∈ P := by
  rcases ha with ⟨x, y, _, rfl⟩ | ⟨l, hn, h₃, rfl⟩
  · have hxy : (G.map ι).Adj x y := h _ (Finset.mem_singleton_self _)
    obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj ι G _ _).mp hxy
    refine ⟨G.subgraphOfAdj hab, .inr ?_, ?_⟩
    · have hd := ambientEdgeCard (G.subgraphOfAdj hab)
      rw [G.edgeSet_subgraphOfAdj hab, Set.ncard_singleton] at hd
      convert! hd
    · intro e
      rw [G.edgeSet_subgraphOfAdj hab, Set.mem_singleton_iff, Finset.mem_singleton]
      exact ι.sym2Map.injective.eq_iff.symm
  · obtain ⟨u, p, hp, he⟩ := liftRing G ι hn h₃ (fun e he => h e (List.mem_toFinset.mpr he))
    refine ⟨p.toSubgraph, cyclePiece p hp, fun e => ?_⟩
    rw [p.edgeSet_toSubgraph, Walk.mem_edgeSet, List.mem_toFinset, ← he]
    exact (List.mem_map_of_injective ι.sym2Map.injective).symm
end Pieces

section Partition
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (ι : V ↪ ℕ)

private theorem memLabelled {e : Edge} :
    e ∈ G.edgeFinset.map ι.sym2Map ↔ e ∈ (G.map ι).edgeSet := by
  change e ∈ (↑(G.edgeFinset.map ι.sym2Map) : Set Edge) ↔ _
  rw [Finset.coe_map, coe_edgeFinset, edgeSet_map]

private theorem labelledOn : On (Finset.univ.map ι) (G.edgeFinset.map ι.sym2Map) := by
  intro x y hxy
  obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj ι G x y).mp ((memLabelled G ι).mp hxy)
  exact ⟨Finset.mem_map_of_mem _ (Finset.mem_univ _), Finset.mem_map_of_mem _ (Finset.mem_univ _),
    ι.injective.ne hab.ne⟩

private theorem ofCover [DecidableEq V] {k : ℝ} (h : Cover (G.edgeFinset.map ι.sym2Map) k) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧
      (D.card : ℝ) ≤ k := by
  let E := G.edgeFinset.map ι.sym2Map
  obtain ⟨M, hAtom, hbind, hcard⟩ := h
  have hmem (e : Edge) : e ∈ E ↔ ∃ P ∈ M, e ∈ P := by
    change e ∈ E.val ↔ ∃ P ∈ M, e ∈ P.val
    rw [← hbind, Multiset.mem_bind]
  have hnd : (M.bind Finset.val).Nodup := hbind ▸ E.nodup
  have hdisj {P Q : Edges} (hp : P ∈ M) (hq : Q ∈ M) (hne : P ≠ Q) : Disjoint P.val Q.val :=
    (Multiset.nodup_bind.mp hnd).2.forall hp hq hne
  -- Choose one representative for each distinct atom.
  have lift (t : ↥M.toFinset) := liftAtom (G := G) ι (hAtom t (Multiset.mem_toFinset.mp t.2))
    (fun e he => (memLabelled G ι).mp ((hmem e).mpr ⟨t, Multiset.mem_toFinset.mp t.2, he⟩))
  choose rep hrep using lift
  let D := Finset.univ.image rep
  have hc : D.card ≤ M.card := calc
    D.card ≤ (Finset.univ : Finset ↥M.toFinset).card := Finset.card_image_le
    _ = M.toFinset.card := by simp
    _ ≤ M.card := M.toFinset_card_le
  refine ⟨D, ?_, ⟨?_, ?_⟩, (Nat.cast_le.mpr hc).trans hcard⟩
  · intro H hH
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hH
    exact (hrep t).1
  · intro H hH K hK hne
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hK
    have hts : t.val ≠ s.val := fun h => hne (congrArg rep (Subtype.ext h))
    have hd := hdisj (Multiset.mem_toFinset.mp t.2) (Multiset.mem_toFinset.mp s.2) hts
    exact Set.disjoint_left.mpr fun {e} ht hs =>
      Multiset.disjoint_left.mp hd (((hrep t).2 e).mp ht) (((hrep s).2 e).mp hs)
  · ext e
    refine Set.mem_iUnion₂.trans ⟨fun ⟨H, _, he⟩ => H.edgeSet_subset he, fun he => ?_⟩
    have he' : ι.sym2Map e ∈ E := Finset.mem_map_of_mem _ (mem_edgeFinset.mpr he)
    obtain ⟨P, hP, heP⟩ := (hmem _).mp he'
    let t : ↥M.toFinset := ⟨P, Multiset.mem_toFinset.mpr hP⟩
    exact ⟨rep t, Finset.mem_image_of_mem _ (Finset.mem_univ _), ((hrep t).2 e).mpr heP⟩
end Partition
end Bridge

/-- A uniform linear bound for the finite edge-set formulation implies the conjectured
asymptotic decomposition for graphs in every finite vertex type. -/
theorem bridge (h : ∃ C ≥ (0 : ℝ), ∀ (S : VSet) (E : Edges), On S E → Cover E (C * S.card)) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph, (∀ H ∈ D, Bridge.IsCycleOrEdge H.coe) ∧
        IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨C, _, cover⟩ := h
  refine ⟨fun n => C * n, (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).const_mul_left C, ?_⟩
  intro V _ _ G
  let ι : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  simpa using Bridge.ofCover G ι (cover _ _ (Bridge.labelledOn G ι))

end EG

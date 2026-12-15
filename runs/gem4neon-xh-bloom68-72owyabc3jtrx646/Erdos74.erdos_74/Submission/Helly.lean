import Submission.OddCycles

/-!
# Helly / Transversal Lemma for Short Odd Walks

This file proves that for a finite graph `G`, if every subgraph on at most `hellyBound D M`
vertices can be made bipartite by deleting at most `M` edges, then there exists a set `E` of at
most `M` edges of `G` such that `G \ E` has no closed odd walk of length `≤ D`.
-/

namespace Erdos74Proof

open SimpleGraph

universe u

/-- Vertex-count bound for the Helly / Transversal Lemma. -/
def hellyBound (D : ℕ) : ℕ → ℕ
  | 0 => D
  | m + 1 => D * (hellyBound D m + 1)

/-- For any closed walk of positive length, the vertex set of `w.toSubgraph` has `ncard ≤ w.length`. -/
lemma verts_ncard_toSubgraph_le_length {V : Type u} {G : SimpleGraph V} {v : V}
    (w : G.Walk v v) (hpos : 0 < w.length) :
    w.toSubgraph.verts.ncard ≤ w.length := by
  classical
  cases w with
  | nil => simp at hpos
  | cons hadj w' =>
    have hverts : (SimpleGraph.Walk.cons hadj w').toSubgraph.verts = {x | x ∈ w'.support} := by
      rw [SimpleGraph.Walk.verts_toSubgraph]
      ext x
      simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.support_cons, List.mem_cons]
      constructor
      · rintro (rfl | hx)
        · exact w'.end_mem_support
        · exact hx
      · exact Or.inr
    rw [hverts]
    have hfin : ({x | x ∈ w'.support} : Set V) = (w'.support.toFinset : Set V) := by
      ext x; simp
    rw [hfin, Set.ncard_coe_finset]
    calc w'.support.toFinset.card
        ≤ w'.support.length := List.toFinset_card_le w'.support
      _ = w'.length + 1 := w'.length_support
      _ = (SimpleGraph.Walk.cons hadj w').length := rfl

/-- Helper: map a subgraph of `G.deleteEdges s` into a subgraph of `G` with the same vertices
and adjacency relation. -/
private def liftSubgraph {V : Type u} {G : SimpleGraph V} {s : Set (Sym2 V)}
    (H : (G.deleteEdges s).Subgraph) : G.Subgraph where
  verts := H.verts
  Adj u v := H.Adj u v
  adj_sub h := (SimpleGraph.deleteEdges_le s) (H.adj_sub h)
  edge_vert h := H.edge_vert h
  symm := H.symm

private lemma mem_edgeSet_deleteEdges {V : Type u} {G : SimpleGraph V} {H : G.Subgraph}
    {s : Set (Sym2 V)} {e : Sym2 V} :
    e ∈ (H.deleteEdges s).edgeSet ↔ e ∈ H.edgeSet ∧ e ∉ s := by
  induction e using Sym2.ind with
  | _ x y =>
    simp [SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Subgraph.deleteEdges_adj]

/-- Union of a finset-indexed family of subgraphs has vertex set equal to the union of their
vertex sets. -/
private lemma verts_finset_sup {V : Type u} {G : SimpleGraph V} {ι : Type*}
    (s : Finset ι) (f : ι → G.Subgraph) :
    (s.sup f).verts = ⋃ i ∈ s, (f i).verts := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, SimpleGraph.Subgraph.verts_sup, ih]
    ext x
    simp

/-- `Finset.sup` monotonicity for subgraph adjacency. -/
private lemma adj_le_finset_sup {V : Type u} {G : SimpleGraph V} {ι : Type*}
    {s : Finset ι} {f : ι → G.Subgraph} {i : ι} (hi : i ∈ s) :
    f i ≤ s.sup f :=
  Finset.le_sup hi

/-- Helly / Transversal Lemma for short odd walks on finite graphs. -/
theorem helly_odd_walk {V : Type u} [Fintype V] (D : ℕ) :
    ∀ (M : ℕ) (G : SimpleGraph V),
    (∀ A : G.Subgraph, A.verts.ncard ≤ hellyBound D M →
      ∃ E : Finset (Sym2 V), E.card ≤ M ∧
        (A.deleteEdges (E : Set (Sym2 V))).coe.Colorable 2) →
    ∃ E : Finset (Sym2 V), E.card ≤ M ∧
      HasNoShortOddWalk (G.deleteEdges (E : Set (Sym2 V))) D
  | 0, G, hHyp => by
      refine ⟨∅, by simp, ?_⟩
      intro v w hodd
      by_contra hle
      push Not at hle
      let wG : G.Walk v v := w.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
      have hlenG : wG.length = w.length := SimpleGraph.Walk.length_map _ w
      have hoddG : Odd wG.length := hlenG.symm ▸ hodd
      have hposG : 0 < wG.length := by
        obtain ⟨k, hk⟩ := hoddG
        omega
      have hcard : wG.toSubgraph.verts.ncard ≤ hellyBound D 0 := by
        calc wG.toSubgraph.verts.ncard
            ≤ wG.length := verts_ncard_toSubgraph_le_length wG hposG
          _ = w.length := hlenG
          _ ≤ D := hle
      obtain ⟨E, hEcard, hCol⟩ := hHyp wG.toSubgraph hcard
      have hEempty : E = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hEcard)
      subst hEempty
      refine not_colorable_two_of_odd_walk_subgraph wG hoddG ?_ ?_ hCol
      · intro x hx
        rw [SimpleGraph.Subgraph.deleteEdges_verts, SimpleGraph.Walk.verts_toSubgraph]
        exact hx
      · intro e he
        rw [mem_edgeSet_deleteEdges, SimpleGraph.Walk.edgeSet_toSubgraph]
        exact ⟨he, by simp⟩
  | M + 1, G, hHyp => by
      classical
      by_cases hG : HasNoShortOddWalk G D
      · refine ⟨∅, by simp, ?_⟩
        exact hG.mono_graph (SimpleGraph.deleteEdges_le _)
      · unfold HasNoShortOddWalk at hG
        push Not at hG
        obtain ⟨v, w, hodd, hlen⟩ := hG
        have hpos : 0 < w.length := by
          obtain ⟨k, hk⟩ := hodd
          omega
        let C : G.Subgraph := w.toSubgraph
        let edgeSetFin : Finset (Sym2 V) := w.edges.toFinset
        have hEdgeCard : edgeSetFin.card ≤ D := by
          calc edgeSetFin.card
              ≤ w.edges.length := List.toFinset_card_le w.edges
            _ = w.length := w.length_edges
            _ ≤ D := hlen
        have hCcard : C.verts.ncard ≤ D :=
          (verts_ncard_toSubgraph_le_length w hpos).trans hlen
        by_cases hGood : ∃ e ∈ edgeSetFin,
            ∀ A : (G.deleteEdges ({e} : Set (Sym2 V))).Subgraph,
              A.verts.ncard ≤ hellyBound D M →
              ∃ E : Finset (Sym2 V), E.card ≤ M ∧
                (A.deleteEdges (E : Set (Sym2 V))).coe.Colorable 2
        · -- Subcase 2a: deleting one edge `e` of `w` drops the local bipartization bound to `M`
          obtain ⟨e, _, heGood⟩ := hGood
          obtain ⟨E', hE'card, hNoWalk⟩ :=
            helly_odd_walk D M (G.deleteEdges ({e} : Set (Sym2 V))) heGood
          refine ⟨insert e E', ?_, ?_⟩
          · exact (Finset.card_insert_le e E').trans (Nat.add_le_add_right hE'card 1)
          · refine hNoWalk.mono_graph ?_
            intro x y hxy
            rw [SimpleGraph.deleteEdges_adj] at hxy ⊢
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨⟨hxy.1, ?_⟩, ?_⟩
            · intro heq
              apply hxy.2
              simp only [Set.mem_singleton_iff] at heq
              subst heq
              exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
            · intro hmem
              apply hxy.2
              exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hmem))
        · -- Subcase 2b: every edge `e` of `w` has a witness subgraph `H_e` requiring > M deletions
          push Not at hGood
          have hWitness : ∀ e : Sym2 V, e ∈ edgeSetFin →
              ∃ H : (G.deleteEdges ({e} : Set (Sym2 V))).Subgraph,
                H.verts.ncard ≤ hellyBound D M ∧
                ∀ E : Finset (Sym2 V), E.card ≤ M →
                  ¬ (H.deleteEdges (E : Set (Sym2 V))).coe.Colorable 2 := hGood
          let getH : (e : Sym2 V) → (he : e ∈ edgeSetFin) →
              (G.deleteEdges ({e} : Set (Sym2 V))).Subgraph :=
            fun e he => Classical.choose (hWitness e he)
          have getH_card : ∀ e (he : e ∈ edgeSetFin),
              (getH e he).verts.ncard ≤ hellyBound D M :=
            fun e he => (Classical.choose_spec (hWitness e he)).1
          have getH_notCol : ∀ e (he : e ∈ edgeSetFin) (E : Finset (Sym2 V)), E.card ≤ M →
              ¬ ((getH e he).deleteEdges (E : Set (Sym2 V))).coe.Colorable 2 :=
            fun e he => (Classical.choose_spec (hWitness e he)).2
          let liftPiece : Sym2 V → G.Subgraph :=
            fun e => if he : e ∈ edgeSetFin then liftSubgraph (getH e he) else ⊥
          let H : G.Subgraph := C ⊔ edgeSetFin.sup liftPiece
          have hHcard : H.verts.ncard ≤ hellyBound D (M + 1) := by
            have hSub : H.verts = C.verts ∪ ⋃ e ∈ edgeSetFin, (liftPiece e).verts := by
              rw [SimpleGraph.Subgraph.verts_sup, verts_finset_sup]
            rw [hSub]
            have hUnionLe : (⋃ e ∈ edgeSetFin, (liftPiece e).verts).ncard ≤
                ∑ e ∈ edgeSetFin, (liftPiece e).verts.ncard := by
              have hfin : (⋃ e ∈ edgeSetFin, (liftPiece e).verts) =
                  ((edgeSetFin.biUnion (fun e => (liftPiece e).verts.toFinset)) : Set V) := by
                ext x; simp
              rw [hfin, Set.ncard_coe_finset]
              calc (edgeSetFin.biUnion (fun e => (liftPiece e).verts.toFinset)).card
                  ≤ ∑ e ∈ edgeSetFin, ((liftPiece e).verts.toFinset).card :=
                    Finset.card_biUnion_le
                _ = ∑ e ∈ edgeSetFin, (liftPiece e).verts.ncard := by
                    refine Finset.sum_congr rfl fun e _ => ?_
                    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
            have hSumLe : ∑ e ∈ edgeSetFin, (liftPiece e).verts.ncard ≤
                edgeSetFin.card * hellyBound D M := by
              calc ∑ e ∈ edgeSetFin, (liftPiece e).verts.ncard
                  ≤ ∑ _e ∈ edgeSetFin, hellyBound D M := by
                    refine Finset.sum_le_sum fun e he => ?_
                    simp only [liftPiece, he, ↓reduceDIte, liftSubgraph]
                    exact getH_card e he
                _ = edgeSetFin.card * hellyBound D M := by simp
            calc (C.verts ∪ ⋃ e ∈ edgeSetFin, (liftPiece e).verts).ncard
                ≤ C.verts.ncard + (⋃ e ∈ edgeSetFin, (liftPiece e).verts).ncard :=
                  Set.ncard_union_le _ _
              _ ≤ D + edgeSetFin.card * hellyBound D M := Nat.add_le_add hCcard (hUnionLe.trans hSumLe)
              _ ≤ D + D * hellyBound D M :=
                  Nat.add_le_add_left (Nat.mul_le_mul_right _ hEdgeCard) D
              _ = D * (hellyBound D M + 1) := by ring
              _ = hellyBound D (M + 1) := rfl
          obtain ⟨F, hFcard, hFCol⟩ := hHyp H hHcard
          -- `F` must hit at least one edge of `w`
          have hHit : ∃ e ∈ edgeSetFin, e ∈ F := by
            by_contra hNoHit
            push Not at hNoHit
            refine not_colorable_two_of_odd_walk_subgraph w hodd ?_ ?_ hFCol
            · intro x hx
              rw [SimpleGraph.Subgraph.deleteEdges_verts]
              exact Or.inl (by rw [SimpleGraph.Walk.verts_toSubgraph]; exact hx)
            · intro e he
              rw [mem_edgeSet_deleteEdges]
              refine ⟨?_, ?_⟩
              · rw [SimpleGraph.Subgraph.edgeSet_sup]
                exact Or.inl (by rw [SimpleGraph.Walk.edgeSet_toSubgraph]; exact he)
              · exact fun hmem => hNoHit e (List.mem_toFinset.mpr he) (Finset.mem_coe.mp hmem)
          obtain ⟨e, heEdge, heF⟩ := hHit
          let F' : Finset (Sym2 V) := F.erase e
          have hF'card : F'.card ≤ M := by
            have h1 : F'.card = F.card - 1 := Finset.card_erase_of_mem heF
            omega
          -- Restrict the 2-coloring of `H \ F` to `getH e heEdge \ F'`
          exfalso
          refine getH_notCol e heEdge F' hF'card ?_
          obtain ⟨col⟩ := hFCol
          have hLeH : liftSubgraph (getH e heEdge) ≤ H := by
            have h1 : liftPiece e ≤ edgeSetFin.sup liftPiece := adj_le_finset_sup heEdge
            have h2 : edgeSetFin.sup liftPiece ≤ H := le_sup_right
            have hpiece : liftPiece e = liftSubgraph (getH e heEdge) := by
              simp [liftPiece, heEdge]
            rw [← hpiece]
            exact h1.trans h2
          have hVertsSub : ∀ x, x ∈ ((getH e heEdge).deleteEdges (F' : Set (Sym2 V))).verts →
              x ∈ (H.deleteEdges (F : Set (Sym2 V))).verts := by
            intro x hx
            rw [SimpleGraph.Subgraph.deleteEdges_verts] at hx ⊢
            exact hLeH.1 hx
          refine ⟨SimpleGraph.Coloring.mk (fun x => col ⟨x.1, hVertsSub x.1 x.2⟩) ?_⟩
          intro x y hxy
          apply col.valid
          change (H.deleteEdges (F : Set (Sym2 V))).Adj x.1 y.1
          rw [SimpleGraph.Subgraph.deleteEdges_adj]
          have hxy' : (getH e heEdge).Adj x.1 y.1 ∧ s(x.1, y.1) ∉ (F' : Set (Sym2 V)) := by
            exact (SimpleGraph.Subgraph.deleteEdges_adj _ _ _).mp hxy
          refine ⟨hLeH.2 hxy'.1, ?_⟩
          intro hmemF
          have hne_e : s(x.1, y.1) ≠ e := by
            have hdel := (getH e heEdge).adj_sub hxy'.1
            rw [SimpleGraph.deleteEdges_adj] at hdel
            simpa using hdel.2
          apply hxy'.2
          exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne_e, Finset.mem_coe.mp hmemF⟩)

end Erdos74Proof

import Submission.TurnWords

/-! # Realizing simple transition words as a graph decomposition

An aligned word follows its letters from source to target, returning to its first
source.  When the sources are distinct and the letters name distinct undirected
edges, this traversal is a cycle.  Its subgraph has exactly the sources and the
edges specified by the word.
-/

open SimpleGraph

namespace Erdos184.Turns

variable {V E : Type*}

namespace Word

/-- The subgraph on the sources of a word, using only its specified undirected edges.
For an aligned word all the targets are sources, so every letter contributes its edge. -/
def letterSubgraph (G : SimpleGraph V) (s t : E → V) (hG : ∀ e, G.Adj (s e) (t e))
    (w : Word E) : G.Subgraph where
  verts := {x | x ∈ w.entries.map s}
  Adj x y := x ∈ w.entries.map s ∧ y ∈ w.entries.map s ∧
    s(x, y) ∈ w.entries.map (fun e ↦ s(s e, t e))
  adj_sub {x y} h := by
    obtain ⟨e, _, he⟩ := List.mem_map.mp h.2.2
    rw [← G.mem_edgeSet, ← he]
    exact hG e
  edge_vert h := h.1
  symm := ⟨fun x y h ↦ ⟨h.2.1, h.1, (Sym2.eq_swap (a := x) (b := y)) ▸ h.2.2⟩⟩

/-- Read the letters in order, finishing at the source of `z`.
Keeping the two lists in the conclusion identifies the resulting subgraph exactly. -/
private theorem exists_linear_walk (G : SimpleGraph V) (s t : E → V)
    (hG : ∀ e, G.Adj (s e) (t e)) (a : E) (l : List E) (z : E)
    (h : ∀ r ∈ (a :: l).zip (l ++ [z]), t r.1 = s r.2) :
    ∃ q : G.Walk (s a) (s z),
      q.edges = (a :: l).map (fun e ↦ s(s e, t e)) ∧
      q.support = (a :: l).map s ++ [s z] := by
  induction l generalizing a with
  | nil =>
    have haz : t a = s z := h (a, z) (by simp)
    exact ⟨(haz ▸ hG a).toWalk, by simp [haz], by simp⟩
  | cons b l ih =>
    have hab : t a = s b := h (a, b) (by simp)
    obtain ⟨q, he, hv⟩ := ih b (fun r hr ↦ h r (List.mem_cons_of_mem _ hr))
    exact ⟨q.cons (hab ▸ hG a), by simp [he, hab], by simp [hv]⟩

/-- An aligned word gives a closed walk with exactly its edge list and departure list. -/
private theorem exists_letter_walk (G : SimpleGraph V) (s t : E → V)
    (hG : ∀ e, G.Adj (s e) (t e)) (w : Word E) (ha : w.Aligned s t) :
    ∃ q : G.Walk (s w.start) (s w.start),
      q.edges = w.entries.map (fun e ↦ s(s e, t e)) ∧
      q.support = w.entries.map s ++ [s w.start] ∧
      w.letterSubgraph G s t hG = q.toSubgraph := by
  have hzip := w.turns_eq_zip
  rw [entries, List.rotate_cons_succ, List.rotate_zero] at hzip
  obtain ⟨q, he, hv⟩ := exists_linear_walk G s t hG w.start w.rest w.start
    (fun r hr ↦ ha r (hzip ▸ hr))
  change q.edges = w.entries.map _ at he
  change q.support = w.entries.map s ++ [s w.start] at hv
  have hvert (v : V) : v ∈ w.entries.map s ↔ v ∈ q.toSubgraph.verts := by
    rw [q.mem_verts_toSubgraph, hv, List.mem_append, List.mem_singleton]
    refine ⟨Or.inl, ?_⟩
    rintro (hm | rfl)
    · exact hm
    · exact List.mem_map_of_mem List.mem_cons_self
  refine ⟨q, he, hv, ?_⟩
  ext x y
  · exact hvert x
  · have hadj : q.toSubgraph.Adj x y ↔ s(x, y) ∈ w.entries.map (fun e ↦ s(s e, t e)) := by
      rw [← Subgraph.mem_edgeSet, q.mem_edges_toSubgraph, he]
    exact ⟨fun h ↦ hadj.mpr h.2.2,
      fun h ↦ ⟨(hvert x).mpr h.fst_mem, (hvert y).mpr h.snd_mem, hadj.mp h⟩⟩

/-- The subgraph edges of an aligned word are precisely its undirected letters. -/
theorem mem_edgeSet_letterSubgraph (G : SimpleGraph V) (s t : E → V)
    (hG : ∀ e, G.Adj (s e) (t e)) (w : Word E) (ha : w.Aligned s t) (e : Sym2 V) :
    e ∈ (w.letterSubgraph G s t hG).edgeSet ↔ ∃ i ∈ w.entries, s(s i, t i) = e := by
  obtain ⟨q, he, _, hsub⟩ := exists_letter_walk G s t hG w ha
  rw [hsub, q.mem_edges_toSubgraph, he, List.mem_map]

open scoped Classical in
/-- A source-simple aligned word of distinct edge labels gives a connected 2-regular subgraph. -/
theorem letterSubgraph_connected_regular [Fintype V] (G : SimpleGraph V) (s t : E → V)
    (hG : ∀ e, G.Adj (s e) (t e)) (edge_inj : Function.Injective (fun e ↦ s(s e, t e)))
    (w : Word E) (ha : w.Aligned s t) (hs : w.Simple s) :
    (w.letterSubgraph G s t hG).coe.Connected ∧
      (w.letterSubgraph G s t hG).coe.IsRegularOfDegree 2 := by
  classical
  obtain ⟨q, he, hv, hsub⟩ := exists_letter_walk G s t hG w ha
  have hc : q.IsCycle := by
    refine (Walk.isCycle_def q).mpr ⟨⟨he ▸ (List.Nodup.of_map s hs).map edge_inj⟩, ?_, ?_⟩
    · rintro rfl
      simp [entries] at he
    · apply q.tail_support_perm_dropLast_support.nodup_iff.mpr
      simpa only [hv, List.dropLast_concat, Simple] using hs
  rw [hsub]
  refine ⟨q.toSubgraph_connected.coe, fun v ↦ ?_⟩
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hc.ncard_neighborSet_toSubgraph_eq_two (q.mem_verts_toSubgraph.mp v.property)

end Word

open scoped Classical in
/-- Realize a partition of edge labels into source-simple aligned words as an edge
partition by subgraphs. Forgetting the order of the resulting pieces cannot
increase their number. -/
theorem exists_word_decomposition [Fintype V] [Fintype E] [DecidableEq V]
    (G : SimpleGraph V) (s t : E → V) (hG : ∀ e, G.Adj (s e) (t e))
    (edge_inj : Function.Injective (fun e ↦ s(s e, t e)))
    (edge_surj : ∀ e ∈ G.edgeSet, ∃ i, s(s i, t i) = e)
    (P : List (Word E)) (flatten : (P.flatMap Word.entries).Perm Finset.univ.toList)
    (h : ∀ w ∈ P, w.Aligned s t ∧ w.Simple s) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ P.length := by
  classical
  let piece := Word.letterSubgraph G s t hG
  let D := (P.map piece).toFinset
  have memD (H : G.Subgraph) : H ∈ D ↔ ∃ w ∈ P, piece w = H := by simp [D]
  have memEdge {w : Word E} (hw : w ∈ P) (e : Sym2 V) :
      e ∈ (piece w).edgeSet ↔ ∃ i ∈ w.entries, s(s i, t i) = e :=
    w.mem_edgeSet_letterSubgraph G s t hG (h w hw).1 e
  have hnd : (P.flatMap Word.entries).Nodup := flatten.nodup_iff.mpr Finset.univ.nodup_toList
  have hpairs : P.Pairwise (fun p q ↦ p.entries.Disjoint q.entries) := (List.nodup_flatMap.mp hnd).2
  let : Std.Symm (fun p q : Word E ↦ p.entries.Disjoint q.entries) := ⟨fun _ _ hpq ↦ hpq.symm⟩
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain ⟨w, hw, rfl⟩ := (memD H).mp hH
    exact Or.inl (w.letterSubgraph_connected_regular G s t hG edge_inj (h w hw).1 (h w hw).2)
  · intro H hH K hK hne
    obtain ⟨p, hp, rfl⟩ := (memD H).mp hH
    obtain ⟨q, hq, rfl⟩ := (memD K).mp hK
    have hd := hpairs.forall hp hq (fun heq ↦ hne (congrArg piece heq))
    apply Set.disjoint_left.mpr
    intro e hep heq
    obtain ⟨i, hip, hi⟩ := (memEdge hp e).mp hep
    obtain ⟨j, hjq, hj⟩ := (memEdge hq e).mp heq
    obtain rfl := edge_inj (hi.trans hj.symm)
    exact hd hip hjq
  · ext e
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨H, _, he⟩
      exact H.edgeSet_subset he
    · intro he
      obtain ⟨i, rfl⟩ := edge_surj e he
      have hi : i ∈ P.flatMap Word.entries := flatten.mem_iff.mpr (by simp)
      obtain ⟨w, hw, hi⟩ := List.mem_flatMap.mp hi
      exact ⟨piece w, (memD _).mpr ⟨w, hw, rfl⟩, (memEdge hw _).mpr ⟨i, hi, rfl⟩⟩
  · simpa only [D, List.length_map] using (P.map piece).toFinset_card_le

end Erdos184.Turns

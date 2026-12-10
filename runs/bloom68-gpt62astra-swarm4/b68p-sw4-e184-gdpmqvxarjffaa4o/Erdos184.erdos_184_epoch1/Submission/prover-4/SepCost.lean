import Submission.CostDefs
import Submission.SepDefs

/-! Cost estimates for splitting a graph, peeling long cycles, and covering edges by bags. -/
namespace EG184.Sep
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

private theorem parts_singletons (G : SimpleGraph V) :
    Parts G (G.edgeFinset.image (singleton : Sym2 V → Finset (Sym2 V))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs
    exact Or.inl (Finset.card_singleton e)
  · intro s hs t ht hne
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.disjoint_singleton.mpr (ne_of_apply_ne singleton hne)
  · rw [Finset.image_biUnion]
    exact Finset.biUnion_singleton_eq_self

private theorem cost_attained (G : SimpleGraph V) :
    ∃ D, Parts G D ∧ D.card = cost G := by
  apply Nat.sInf_mem (s := {n | ∃ D, Parts G D ∧ D.card = n})
  exact ⟨_, _, parts_singletons G, rfl⟩

private theorem cost_le_of_parts {G : SimpleGraph V} {D : Finset (Finset (Sym2 V))}
    (hD : Parts G D) : cost G ≤ D.card :=
  Nat.sInf_le (s := {n | ∃ D, Parts G D ∧ D.card = n}) ⟨D, hD, rfl⟩

/-- Using one singleton piece per edge bounds the cost by the number of edges. -/
theorem cost_le_edges (G : SimpleGraph V) : cost G ≤ G.edgeFinset.card :=
  (cost_le_of_parts (parts_singletons G)).trans Finset.card_image_le

private theorem part_subset {G : SimpleGraph V} {D : Finset (Finset (Sym2 V))}
    (hD : Parts G D) {s : Finset (Sym2 V)} (hs : s ∈ D) : (s : Set _) ⊆ G.edgeSet := by
  intro e he
  apply mem_edgeFinset.mp
  rw [← hD.2.2]
  exact Finset.mem_biUnion.mpr ⟨s, hs, he⟩

/-- Combine partitions of a subgraph and of its edge complement. -/
theorem cost_split {G H : SimpleGraph V} (hle : H ≤ G) :
    cost G ≤ cost H + cost (G \ H) := by
  obtain ⟨D, hD, hDc⟩ := cost_attained H
  obtain ⟨E, hE, hEc⟩ := cost_attained (G \ H)
  have hparts : Parts G (D ∪ E) := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      exact (Finset.mem_union.mp hs).elim (hD.1 s) (hE.1 s)
    · rw [Finset.coe_union]
      apply hD.2.1.union hE.2.1
      intro s hs t ht _
      apply Finset.disjoint_left.mpr
      intro e hes het
      have he := part_subset hE ht het
      rw [edgeSet_sdiff] at he
      exact he.2 (part_subset hD hs hes)
    · rw [Finset.union_biUnion, hD.2.2, hE.2.2, ← Finset.coe_inj]
      simp only [Finset.coe_union, coe_edgeFinset, edgeSet_sdiff]
      exact sup_sdiff_cancel_right (edgeSet_mono hle)
  calc
    cost G ≤ (D ∪ E).card := cost_le_of_parts hparts
    _ ≤ D.card + E.card := Finset.card_union_le _ _
    _ = _ := by rw [hDc, hEc]

private theorem cost_bot_eq_zero : cost (⊥ : SimpleGraph V) = 0 := by
  have h := cost_le_edges (⊥ : SimpleGraph V)
  simpa [edgeFinset] using h

private theorem cost_le_one_of_piece (G : SimpleGraph V) (h : Piece G.edgeFinset) : cost G ≤ 1 := by
  have hparts : Parts G {G.edgeFinset} := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [h]
  simpa using cost_le_of_parts hparts

/-- The spanning graph consisting of exactly the edges traversed by a cycle. -/
private theorem cycle_graph {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    ∃ C ≤ G, cost C ≤ 1 ∧ C.edgeFinset.card = p.length := by
  let C := p.toSubgraph.spanningCoe
  have he : C.edgeFinset = p.edges.toFinset := by
    ext e
    rw [mem_edgeFinset, List.mem_toFinset, Subgraph.edgeSet_spanningCoe]
    exact p.mem_edges_toSubgraph
  refine ⟨C, p.toSubgraph.spanningCoe_le, cost_le_one_of_piece C ?_, ?_⟩
  · refine Or.inr ⟨v, p.mapLe le_top, hp.mapLe _, ?_⟩
    rw [Walk.edges_mapLe_eq_edges, he]
  · rw [he, List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]

/-- Keep a graph with only short cycles; each piece charged to the complement
pays for at least `L + 1` removed edges. -/
theorem peel_long [DecidableEq V] (G : SimpleGraph V) (L : ℕ) :
    ∃ H ≤ G, ShortCycles H L ∧
      cost (G \ H) * (L + 1) + H.edgeFinset.card ≤ G.edgeFinset.card := by
  induction hn : G.edgeFinset.card using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases hshort : ShortCycles G L
    · exact ⟨G, le_rfl, hshort, by simp [cost_bot_eq_zero, ← hn]⟩
    · simp only [ShortCycles, not_forall, not_le] at hshort
      obtain ⟨v, p, hp, hlong⟩ := hshort
      obtain ⟨C, hCG, hcostC, hlen⟩ := cycle_graph hp
      generalize hdef : G \ C = R
      have hR : R.edgeFinset = G.edgeFinset \ C.edgeFinset := by
        ext e
        simp only [mem_edgeFinset, Finset.mem_sdiff, ← hdef, edgeSet_sdiff, Set.mem_sdiff]
      have hcount : R.edgeFinset.card + C.edgeFinset.card = G.edgeFinset.card := by
        rw [hR]
        exact Finset.card_sdiff_add_card_eq_card (edgeFinset_mono hCG)
      obtain ⟨H, hHR, hshortH, hbudget⟩ := ih R.edgeFinset.card (by omega) R rfl
      have hH : H ≤ G \ C := hHR.trans hdef.ge
      refine ⟨H, hH.trans sdiff_le, hshortH, ?_⟩
      have hC : C ≤ G \ H := by
        intro x y hxy
        exact ⟨hCG hxy, fun h => (hH h).2 hxy⟩
      have hsplit := cost_split hC
      rw [sdiff_sdiff_comm, hdef] at hsplit
      have hpaid : cost (G \ H) ≤ cost (R \ H) + 1 := by omega
      calc
        cost (G \ H) * (L + 1) + H.edgeFinset.card
            ≤ (cost (R \ H) + 1) * (L + 1) + H.edgeFinset.card := by gcongr
        _ ≤ n := by rw [Nat.add_mul, Nat.one_mul]; omega

omit [Fintype V] in
private theorem piece_map {W : Type*} (j : V ↪ W) {s : Finset (Sym2 V)} (hs : Piece s) :
    Piece (s.map j.sym2Map) := by
  rcases hs with hs | ⟨x, p, hp, rfl⟩
  · exact Or.inl ((Finset.card_map _).trans hs)
  · let φ : (⊤ : SimpleGraph V) →g (⊤ : SimpleGraph W) := (Embedding.completeGraph j).toHom
    refine Or.inr ⟨φ x, p.map φ, hp.map (f := φ) j.injective, ?_⟩
    ext e
    simp only [Walk.edges_map, List.mem_toFinset, List.mem_map, Finset.mem_map]
    rfl

/-- Mapping into a larger vertex type preserves the pieces of a partition. -/
private theorem cost_map_le {W : Type*} [Fintype W] (j : V ↪ W) (G : SimpleGraph V) :
    cost (G.map j) ≤ cost G := by
  obtain ⟨D, hD, hcard⟩ := cost_attained G
  let lift : Finset (Sym2 V) → Finset (Sym2 W) := Finset.map j.sym2Map
  have hparts : Parts (G.map j) (D.image lift) := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
      exact piece_map j (hD.1 a ha)
    · intro s hs t ht hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
      exact (Finset.disjoint_map _).mpr (hD.2.1 ha hb (ne_of_apply_ne lift hne))
    · calc
        (D.image lift).biUnion id = D.biUnion (fun s => s.image j.sym2Map) := by
          rw [Finset.image_biUnion]; simp only [id_eq, lift, Finset.map_eq_image]
        _ = (D.biUnion id).image j.sym2Map := (Finset.biUnion_image (t := id)).symm
        _ = _ := by
          rw [hD.2.2, ← Finset.coe_inj, Finset.coe_image, coe_edgeFinset, coe_edgeFinset, edgeSet_map]
  exact (cost_le_of_parts hparts).trans (Finset.card_image_le.trans hcard.le)

/-- Assign each edge to the first bag containing both endpoints. The induced
subtype graph on each bag lifts back without increasing partition cost. -/
theorem bag_cost_le [DecidableEq V] (G : SimpleGraph V) (B : List (Finset V)) (f : ℕ → ℝ)
    (hc : ∀ x y, G.Adj x y → ∃ s ∈ B, x ∈ s ∧ y ∈ s)
    (hi : ∀ b ∈ B, ∀ H : SimpleGraph (↥b), (cost H : ℝ) ≤ f b.card) :
    (cost G : ℝ) ≤ (B.map (fun b => f b.card)).sum := by
  induction B generalizing G with
  | nil =>
    have hbot : G = ⊥ := eq_bot_iff_forall_not_adj.mpr fun x y hxy => by
      obtain ⟨s, hs, _⟩ := hc x y hxy
      exact List.not_mem_nil hs
    simp [hbot, cost_bot_eq_zero]
  | cons b B ih =>
    let j : (↥b) ↪ V := Function.Embedding.subtype _
    let I : SimpleGraph (↥b) := G.induce (b : Set V)
    let C := I.map j
    have hCG : C ≤ G := G.spanningCoe_induce_le _
    have hhead : (cost C : ℝ) ≤ f b.card := by
      have hlift : (cost C : ℝ) ≤ cost I := by exact_mod_cast cost_map_le j I
      exact hlift.trans (hi b List.mem_cons_self I)
    have hcover : ∀ x y, (G \ C).Adj x y → ∃ s ∈ B, x ∈ s ∧ y ∈ s := by
      intro x y hxy
      obtain ⟨s, hs, hx, hy⟩ := hc x y hxy.1
      rcases List.mem_cons.mp hs with rfl | hs
      · exact False.elim (hxy.2 ⟨hxy.1.ne, ⟨x, hx⟩, ⟨y, hy⟩, hxy.1, rfl, rfl⟩)
      · exact ⟨s, hs, hx, hy⟩
    have htail := ih (G \ C) hcover fun s hs => hi s (List.mem_cons_of_mem b hs)
    calc
      (cost G : ℝ) ≤ cost C + (cost (G \ C) : ℝ) := by exact_mod_cast cost_split hCG
      _ ≤ f b.card + (B.map (fun s => f s.card)).sum := add_le_add hhead htail
      _ = _ := rfl

end EG184.Sep

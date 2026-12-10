import Submission.Core

/-! # Restoring the purchased and recursively decomposed edges

The two families to be glued can live on different vertex types. They are
transported by vertex injections; in particular adding isolated vertices
never changes the vertex set *of a piece* or its connectedness.
-/

open Finset SimpleGraph
open scoped Classical

namespace EGSolve.Amort

variable {V W Z : Type*} [Fintype V] [Fintype W] [Fintype Z]
variable {G P : SimpleGraph V} {A : SimpleGraph W} {B : SimpleGraph Z}

private lemma piece_map_iso (e : A ≃g G) (h : EG184Reduction.Piece A) : EG184Reduction.Piece G := by
  rcases h with ⟨hc, hr⟩ | he
  · refine Or.inl ⟨e.connected_iff.mp hc, ?_⟩
    intro v; obtain ⟨w, rfl⟩ := e.surjective v
    exact (e.degree_eq w).trans (hr w)
  · exact Or.inr (e.card_edgeFinset_eq.symm.trans he)

/-- Transport all the pieces of a budget into an ambient supergraph. -/
private lemma map_family (f : W ↪ V) (hle : A.map f ≤ G) {k : ℕ} (hA : Budget A k) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, EG184Reduction.Piece H.coe) ∧
      (D : Set G.Subgraph).PairwiseDisjoint (·.edgeSet) ∧
      (⋃ H ∈ D, H.edgeSet) = (A.map f).edgeSet ∧ D.card ≤ k := by
  classical
  obtain ⟨F, good, part, bound⟩ := hA
  let copy : A.Copy G := ⟨⟨f, fun h => hle (map_adj_apply.mpr h)⟩, f.injective⟩
  let lift := Subgraph.map copy.toHom
  refine ⟨F.image lift, ?_, ?_, ?_, card_image_le.trans bound⟩
  · intro H hH
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hH
    exact piece_map_iso (copy.isoSubgraphMap X) (good _ hX)
  · intro H hH J hJ hne
    obtain ⟨X, hX, rfl⟩ := mem_image.mp (show H ∈ F.image lift from hH)
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp (show J ∈ F.image lift from hJ)
    change Disjoint (X.map copy.toHom).edgeSet (Y.map copy.toHom).edgeSet
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective copy.injective)
      (part.1 hX hY (fun e => hne (congrArg lift e)))
  · rw [set_biUnion_finset_image, edgeSet_map, ← part.2]
    simp only [lift, Subgraph.edgeSet_map, Set.image_iUnion]
    rfl

/-- Exact gluing for an edge purchase `P` and the graph of unpaid edges. -/
private lemma glue_sdiff (f : W ↪ V) (g : Z ↪ V) (hP : P ≤ G)
    (hA : A.map f = P) (hB : B.map g = G \ P) {a b : ℕ}
    (paid : Budget A a) (rest : Budget B b) : Budget G (a+b) := by
  classical
  obtain ⟨D, gd, dd, ud, kd⟩ := map_family f (hA ▸ hP : A.map f ≤ G) paid
  obtain ⟨E, ge, de, ue, ke⟩ := map_family g (by rw [hB]; exact sdiff_le : B.map g ≤ G) rest
  rw [hA] at ud
  rw [hB, edgeSet_sdiff] at ue
  have hd : Disjoint (⋃ H ∈ D, H.edgeSet) (⋃ H ∈ E, H.edgeSet) := by
    rw [ud, ue]; exact disjoint_sdiff_self_right
  refine ⟨D ∪ E, ?_, ⟨?_, ?_⟩, (card_union_le ..).trans (Nat.add_le_add kd ke)⟩
  · intro H hH; exact (mem_union.mp hH).elim (gd H) (ge H)
  · rw [coe_union, Set.pairwiseDisjoint_union]
    exact ⟨dd, de, fun X hX Y hY _ => hd.mono
      (fun _ he => Set.mem_iUnion₂.mpr ⟨X, hX, he⟩)
      (fun _ he => Set.mem_iUnion₂.mpr ⟨Y, hY, he⟩)⟩
  · rw [set_biUnion_union, ud, ue]
    exact sup_sdiff_cancel_right (edgeSet_mono hP)

private lemma budget_piece (h : EG184Reduction.Piece G) : Budget G 1 := by
  classical
  refine ⟨{⊤}, ?_, ?_, by simp⟩
  · intro H hH; obtain rfl := mem_singleton.mp hH
    exact piece_map_iso Subgraph.topIso.symm h
  · simp [IsDecomposition]

/-- A simple cycle on its actual support is one admissible piece. -/
lemma cycle_budget {v : V} {p : G.Walk v v} (hp : p.IsCycle) : Budget p.toSubgraph.coe 1 := by
  apply budget_piece
  refine Or.inl ⟨p.toSubgraph_connected, fun x => ?_⟩
  rw [Subgraph.coe_degree, Subgraph.degree, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
  exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp x.property)

lemma restore_cycle {v : V} {p : G.Walk v v} (hp : p.IsCycle) {b : ℕ}
    (rest : Budget (G \ p.toSubgraph.spanningCoe) b) : Budget G (1+b) :=
  glue_sdiff (Function.Embedding.subtype _) (Function.Embedding.refl V) p.toSubgraph.spanningCoe_le
    (Subgraph.spanningCoe_coe _) (map_id _) (cycle_budget hp) rest

/-- Restrict all unpaid edges to the complement of `T`. The support inclusion
uses the full-star hypothesis and does not require any vertex in `T` to have
had positive degree. -/
lemma restore_retired (T : Finset V) (hP : P ≤ G)
    (hclear : ∀ ⦃x y⦄, x ∈ T → G.Adj x y → P.Adj x y) {a b : ℕ}
    (paid : Budget P a)
    (rest : Budget (V := ↥Tᶜ) ((G \ P).induce ((Tᶜ : Finset V) : Set V)) b) : Budget G (a+b) := by
  let R := Tᶜ
  have hs : (G \ P).support ⊆ (R : Set V) := by
    rintro x ⟨y, hxy⟩
    exact mem_compl.mpr fun hx => hxy.2 (hclear hx hxy.1)
  exact glue_sdiff (Function.Embedding.refl V) (Function.Embedding.subtype _) hP (map_id _)
    (((G \ P).spanningCoe_induce_eq_self (R : Set V)).mpr hs) paid rest

end EGSolve.Amort

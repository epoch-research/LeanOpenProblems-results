import Submission.Interfaces
import Submission.REPieces

/-! Transfer a linear cost bound on labeled edge sets to decompositions of finite graphs. -/
namespace EG184

open SimpleGraph

namespace RE

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open scoped Classical in
private def Good (H : G.Subgraph) : Prop :=
  (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1

/-- A partial decomposition in the fixed ambient graph. The labels specify the edge
set it must cover, even when the cost derivation describes only a part of `G`. -/
private structure PartialDecomp (f : V ↪ ℕ) (G : SimpleGraph V) (E : Edges) (k : ℕ)
    (D : Finset G.Subgraph) : Prop where
  good : ∀ H ∈ D, Good H
  disj : (D : Set G.Subgraph).PairwiseDisjoint (fun H => H.edgeSet)
  cover : (⋃ H ∈ D, H.edgeSet) = f.sym2Map ⁻¹' (E : Set (Sym2 ℕ))
  bound : D.card ≤ k

variable {f : V ↪ ℕ} {A B : Edges} {j k : ℕ} {D F : Finset G.Subgraph}

private lemma onePiece {H : G.Subgraph} (hg : Good H)
    (he : f.sym2Map '' H.edgeSet = (A : Set (Sym2 ℕ))) : PartialDecomp f G A 1 {H} where
  good := by simpa using hg
  disj := by simp
  cover := by rw [Finset.set_biUnion_singleton, ← he, Set.preimage_image_eq _ f.sym2Map.injective]
  bound := by simp

private lemma mem_labels (hD : PartialDecomp f G A j D) {H : G.Subgraph} (hH : H ∈ D)
    {e : Sym2 V} (he : e ∈ H.edgeSet) : f.sym2Map e ∈ A := by
  have h : e ∈ ⋃ H ∈ D, H.edgeSet := Finset.subset_set_biUnion_of_mem hH he
  rwa [hD.cover] at h

open scoped Classical in
private lemma joinPieces (hd : Disjoint A B) (hD : PartialDecomp f G A j D)
    (hF : PartialDecomp f G B k F) : PartialDecomp f G (A ∪ B) (j + k) (D ∪ F) where
  good H hm := (Finset.mem_union.mp hm).elim (hD.good H) (hF.good H)
  disj := by
    rw [Finset.coe_union]
    apply hD.disj.union hF.disj
    intro X hX Y hY _
    exact Set.disjoint_left.mpr fun _ heX heY =>
      Finset.disjoint_left.mp hd (mem_labels hD hX heX) (mem_labels hF hY heY)
  cover := by rw [Finset.set_biUnion_union, hD.cover, hF.cover, Finset.coe_union, Set.preimage_union]
  bound := (Finset.card_union_le D F).trans (Nat.add_le_add hD.bound hF.bound)

private lemma realizeCost (f : V ↪ ℕ) (G : SimpleGraph V) {E : Edges} {k : ℕ}
    (hc : Cost E k) (hE : (E : Set (Sym2 ℕ)) ⊆ (G.map f).edgeSet) :
    ∃ D, PartialDecomp f G E k D := by
  classical
  induction hc with
  | empty => exact ⟨∅, by constructor <;> simp⟩
  | edge e =>
    obtain ⟨H, hg, he⟩ := edgePiece f (hE (Finset.mem_singleton_self e))
    exact ⟨{H}, onePiece (Or.inr hg) (by simpa only [Finset.coe_singleton] using he)⟩
  | cycle p hn hl =>
    obtain ⟨H, hg, he⟩ := cyclePiece f hn hl hE
    exact ⟨{H}, onePiece (Or.inl hg) he⟩
  | union hd _ _ ihA ihB =>
    obtain ⟨D, hD⟩ := ihA (fun _ he => hE (Finset.mem_union_left _ he))
    obtain ⟨F, hF⟩ := ihB (fun _ he => hE (Finset.mem_union_right _ he))
    exact ⟨D ∪ F, joinPieces hd hD hF⟩
  | mono _ hjk ih =>
    obtain ⟨D, hD⟩ := ih hE
    exact ⟨D, hD.good, hD.disj, hD.cover, hD.bound.trans hjk⟩

end RE

open scoped Classical in
/-- Realize a labeled linear bound with the same constant for every finite graph. -/
theorem realizeLinear (h : LinearBound) : ∃ c : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      SimpleGraph.IsDecomposition G D ∧ D.card ≤ c * Fintype.card V := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  intro V _ _ G
  let f : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  let X := Finset.univ.map f
  let E := G.edgeFinset.map f.sym2Map
  have hX : X.card = Fintype.card V := by simp [X]
  have hE : (E : Set (Sym2 ℕ)) = (G.map f).edgeSet := by
    simp only [E, Finset.coe_map, coe_edgeFinset, SimpleGraph.edgeSet_map]
  have hon : On X E := by
    intro a b hab
    have hadj : s(a,b) ∈ (G.map f).edgeSet := hE.le hab
    obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj f G a b).mp hadj
    exact ⟨by simp [X], by simp [X], f.injective.ne huv.ne⟩
  obtain ⟨D, hD⟩ := RE.realizeCost f G (hc X E hon) hE.le
  refine ⟨D, hD.good, ⟨hD.disj, ?_⟩, by simpa only [hX] using hD.bound⟩
  rw [hD.cover, hE, SimpleGraph.edgeSet_map, Set.preimage_image_eq _ f.sym2Map.injective]

end EG184

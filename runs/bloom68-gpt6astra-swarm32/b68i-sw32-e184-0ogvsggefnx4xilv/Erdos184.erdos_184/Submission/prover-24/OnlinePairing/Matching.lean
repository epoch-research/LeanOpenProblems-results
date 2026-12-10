import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Order.Preorder.Finite

/-!
# Matchings used by the online bipartite pairing construction

A matching is recorded as a spanning simple graph together with its exact
finite support. In particular no isolated ambient vertex is mistakenly counted
as a matched vertex. The maximal-complement lemma includes the parity of the
unmatched clique.
-/

namespace OnlinePairing

open SimpleGraph
open scoped Classical

variable {A : Type*}

/-- A simple matching whose saturated vertices are exactly `S`. -/
structure MatchingOn (M : SimpleGraph A) (S : Finset A) : Prop where
  mem_of_adj : ∀ ⦃a b⦄, M.Adj a b → a ∈ S
  exists_unique : ∀ a ∈ S, ∃! b, M.Adj a b

namespace MatchingOn

variable {M N : SimpleGraph A} {S T : Finset A}

lemma mem_right (h : MatchingOn M S) {a b : A} (hab : M.Adj a b) : b ∈ S :=
  h.mem_of_adj hab.symm

lemma unique (h : MatchingOn M S) {a b d : A} (hab : M.Adj a b)
    (had : M.Adj a d) : b = d :=
  (h.exists_unique a (h.mem_of_adj hab)).unique hab had

lemma mem_iff (h : MatchingOn M S) (a : A) : a ∈ S ↔ ∃ b, M.Adj a b := by
  constructor
  · intro ha
    exact (h.exists_unique a ha).exists
  · rintro ⟨b, hab⟩
    exact h.mem_of_adj hab

lemma edge_eq (h : MatchingOn M S) {e f : Sym2 A}
    (he : e ∈ M.edgeSet) (hf : f ∈ M.edgeSet) {a : A}
    (hae : a ∈ e) (haf : a ∈ f) : e = f := by
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hae
  obtain ⟨d, rfl⟩ := Sym2.mem_iff_exists.mp haf
  exact congrArg (fun t => s(a, t)) (h.unique (a := a) he hf)

lemma edge_mem (h : MatchingOn M S) {e : Sym2 A} (he : e ∈ M.edgeSet)
    {a : A} (ha : a ∈ e) : a ∈ S := by
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp ha
  exact h.mem_of_adj he

lemma empty : MatchingOn (⊥ : SimpleGraph A) ∅ := by
  constructor <;> simp

lemma sup [DecidableEq A] (hM : MatchingOn M S) (hN : MatchingOn N T)
    (hd : Disjoint S T) : MatchingOn (M ⊔ N) (S ∪ T) := by
  constructor
  · intro a b hab
    rcases hab with hab | hab
    · exact Finset.mem_union_left _ (hM.mem_of_adj hab)
    · exact Finset.mem_union_right _ (hN.mem_of_adj hab)
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨b, hab, hb⟩ := hM.exists_unique a ha
      refine ⟨b, Or.inl hab, ?_⟩
      intro d had
      rcases had with had | had
      · exact hb d had
      · exact (Finset.disjoint_left.mp hd ha (hN.mem_of_adj had)).elim
    · obtain ⟨b, hab, hb⟩ := hN.exists_unique a ha
      refine ⟨b, Or.inr hab, ?_⟩
      intro d had
      rcases had with had | had
      · exact (Finset.disjoint_left.mp hd (hM.mem_of_adj had) ha).elim
      · exact hb d had

/-- Forgetting isolated ambient vertices produces the usual matching subgraph. -/
def toSubgraph (h : MatchingOn M S) : M.Subgraph where
  verts := (S : Set A)
  Adj := M.Adj
  adj_sub := id
  edge_vert := fun ha => h.mem_of_adj ha
  symm := M.symm

lemma isMatching_toSubgraph (h : MatchingOn M S) : h.toSubgraph.IsMatching :=
  fun _ ha => h.exists_unique _ ha

lemma even_card [Fintype A] (h : MatchingOn M S) : Even S.card := by
  classical
  have he := h.isMatching_toSubgraph.even_card
  have hs : h.toSubgraph.verts.toFinset = S := by
    ext a
    exact Set.mem_toFinset
  rwa [hs] at he

end MatchingOn

/-- A matching subgraph supplies the exact-support spanning API. -/
lemma matchingOn_spanningCoe [Fintype A] {G : SimpleGraph A} {M : G.Subgraph}
    (hM : M.IsMatching) : MatchingOn M.spanningCoe M.verts.toFinset := by
  classical
  constructor
  · intro a b hab
    exact Set.mem_toFinset.mpr (M.edge_vert hab)
  · intro a ha
    exact hM (Set.mem_toFinset.mp ha)

/-- Pair all vertices of an even finite clique. -/
theorem exists_matchingOn_clique [Fintype A] (H : SimpleGraph A) (S : Finset A)
    (hc : H.IsClique (S : Set A)) (he : Even S.card) :
    ∃ M : SimpleGraph A, M ≤ H ∧ MatchingOn M S := by
  classical
  obtain ⟨M, hv, hm⟩ := (hc.even_iff_exists_isMatching S.finite_toSet).mp
    (by simpa using he)
  refine ⟨M.spanningCoe, M.spanningCoe_le, ?_⟩
  simpa [hv] using matchingOn_spanningCoe hm

/-- Any even finite set admits a pairing. -/
theorem exists_matchingOn [Fintype A] (S : Finset A) (he : Even S.card) :
    ∃ M : SimpleGraph A, MatchingOn M S := by
  obtain ⟨M, _, hM⟩ := exists_matchingOn_clique (⊤ : SimpleGraph A) S
    (by intro a ha b hb hab; exact hab) he
  exact ⟨M, hM⟩

/-- A maximal matching in the complement leaves an even clique unmatched.
Every matching edge is a nonedge of the old auxiliary graph. -/
theorem exists_complement_matching [Fintype A] (H : SimpleGraph A)
    (S : Finset A) (he : Even S.card) :
    ∃ (T : Finset A) (M : SimpleGraph A), T ⊆ S ∧ Even T.card ∧
      H.IsClique (T : Set A) ∧ MatchingOn M (S \ T) ∧ Disjoint M H := by
  classical
  let P : Hᶜ.Subgraph → Prop := fun M => M.IsMatching ∧ M.verts ⊆ (S : Set A)
  have hbot : P ⊥ := by
    constructor
    · intro a ha
      exact ha.elim
    · exact Set.empty_subset _
  obtain ⟨M, _, hmax⟩ := Finite.exists_le_maximal hbot
  have hm : M.IsMatching := hmax.prop.1
  have hms : M.verts.toFinset ⊆ S := by
    intro a ha
    exact hmax.prop.2 (Set.mem_toFinset.mp ha)
  let T := S \ M.verts.toFinset
  have hT : T ⊆ S := Finset.sdiff_subset
  have hpair : MatchingOn M.spanningCoe (S \ T) := by
    have hs : S \ T = M.verts.toFinset := by
      dsimp [T]
      ext a
      simp only [Finset.mem_sdiff]
      have := @hms a
      tauto
    rw [hs]
    exact matchingOn_spanningCoe hm
  refine ⟨T, M.spanningCoe, hT, ?_, ?_, hpair, ?_⟩
  · dsimp [T]
    rw [Finset.card_sdiff_of_subset hms]
    exact he.tsub hm.even_card
  · intro a ha b hb hab
    by_contra hn
    have hac : Hᶜ.Adj a b := ⟨hab, hn⟩
    have haM : a ∉ M.verts := by
      simpa [T] using (Finset.mem_sdiff.mp ha).2
    have hbM : b ∉ M.verts := by
      simpa [T] using (Finset.mem_sdiff.mp hb).2
    have hdisj : Disjoint M.support (Hᶜ.subgraphOfAdj hac).support := by
      apply Set.disjoint_left.mpr
      intro x hx hx'
      have hxM : x ∈ M.verts := M.support_subset_verts hx
      have hxpair := (Hᶜ.subgraphOfAdj hac).support_subset_verts hx'
      simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxpair
      rcases hxpair with rfl | rfl
      · exact haM hxM
      · exact hbM hxM
    have hP : P (M ⊔ Hᶜ.subgraphOfAdj hac) := by
      refine ⟨hm.sup (Subgraph.IsMatching.subgraphOfAdj hac) hdisj, ?_⟩
      intro x hx
      rcases hx with hx | hx
      · exact hmax.prop.2 hx
      · simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact hT ha
        · exact hT hb
    have hle : M ⊔ Hᶜ.subgraphOfAdj hac ≤ M := hmax.2 hP le_sup_left
    have hmem : a ∈ (M ⊔ Hᶜ.subgraphOfAdj hac).verts :=
      Or.inr (by simp)
    exact haM (hle.1 hmem)
  · apply disjoint_left.mpr
    intro a b hm' hh
    exact (M.adj_sub hm').2 hh

end OnlinePairing

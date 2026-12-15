/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FormalConjecturesUtil

/-!
# Cycle-and-Edge Decomposition Primitives and Compositional Algebra

This module provides the foundational algebra of decompositions of a finite `SimpleGraph` into
simple cycles (`Connected ∧ IsRegularOfDegree 2`) and single edges (`edgeFinset.card = 1`),
matching `Erdos184.IsCycleOrEdge` definitionally.
-/

open SimpleGraph

namespace Erdos184Proof

/-- Definitionally identical to `Erdos184.IsCycleOrEdge` in `Submission/Spec.lean`. -/
def IsCycleOrEdgePiece {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open scoped Classical in
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

/-- Every valid cycle-or-edge graph on `U` has at least one adjacent pair of vertices. -/
lemma IsCycleOrEdgePiece.exists_adj {U : Type*} [Fintype U] {K : SimpleGraph U}
    (hK : IsCycleOrEdgePiece K) : ∃ a b : U, K.Adj a b := by
  open scoped Classical in
  unfold IsCycleOrEdgePiece at hK
  open scoped Classical in
  rcases hK with ⟨hconn, hreg⟩ | hedge
  · obtain ⟨v⟩ := hconn.nonempty
    have hdeg : 0 < K.degree v := by
      have hrv := hreg v
      omega
    obtain ⟨w, hvw⟩ := (K.degree_pos_iff_exists_adj v).mp hdeg
    exact ⟨v, w, hvw⟩
  · have hpos : 0 < K.edgeFinset.card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    induction e with
    | h u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      exact ⟨u, v, he⟩

/-- Helper criterion for `IsCycleOrEdgePiece` via a unique edge `s(u', v')`. -/
lemma IsCycleOrEdgePiece.of_unique_edge {U : Type*} [Fintype U] {K : SimpleGraph U}
    (u' v' : U) (hiff : ∀ a b : U, K.Adj a b ↔ s(a, b) = s(u', v')) :
    IsCycleOrEdgePiece K := by
  unfold IsCycleOrEdgePiece
  open scoped Classical in
  right
  open scoped Classical in
  have heq : K.edgeFinset = {s(u', v')} := by
    ext e
    induction e with
    | h a b =>
      simp [hiff a b]
  open scoped Classical in
  rw [heq, Finset.card_singleton]

/-- Helper criterion for `IsCycleOrEdgePiece` via connectedness and degree `2`. -/
lemma IsCycleOrEdgePiece.of_connected_deg_two {U : Type*} [Fintype U] {K : SimpleGraph U}
    (hconn : K.Connected)
    (hdeg : open scoped Classical in ∀ v : U, (K.neighborSet v).ncard = 2) :
    IsCycleOrEdgePiece K := by
  unfold IsCycleOrEdgePiece
  open scoped Classical in
  left
  open scoped Classical in
  refine ⟨hconn, fun v ↦ ?_⟩
  open scoped Classical in
  rw [← card_neighborSet_eq_degree, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
  exact hdeg v

open scoped Classical in
/-- Graph isomorphism preserves `IsCycleOrEdgePiece`. -/
lemma IsCycleOrEdgePiece.of_iso {U W : Type*} [Fintype U] [Fintype W]
    {H₁ : SimpleGraph U} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂)
    (h : IsCycleOrEdgePiece H₁) : IsCycleOrEdgePiece H₂ := by
  unfold IsCycleOrEdgePiece at h ⊢
  rcases h with ⟨hconn, hreg⟩ | hedge
  · left
    refine ⟨e.connected_iff.mp hconn, fun w ↦ ?_⟩
    have hdeg : H₂.degree w = H₁.degree (e.symm w) := by simp
    rw [hdeg, hreg (e.symm w)]
  · right
    have hcard : H₂.edgeFinset.card = H₁.edgeFinset.card := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, coe_edgeFinset, coe_edgeFinset]
      have heq : H₂.edgeSet = Sym2.map e '' H₁.edgeSet := by
        ext z
        induction z with
        | h a b =>
          simp only [mem_edgeSet, Set.mem_image]
          constructor
          · intro hab
            refine ⟨s(e.symm a, e.symm b), ?_, by simp⟩
            exact e.symm.map_rel_iff.mpr hab
          · rintro ⟨z', hz', hez⟩
            induction z' with
            | h u v =>
              simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
                Prod.swap_prod_mk] at hez
              rcases hez with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact e.map_rel_iff.mpr hz'
              · exact (e.map_rel_iff.mpr hz').symm
      rw [heq, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]
    omega

open scoped Classical in
/-- Every valid cycle-or-edge subgraph piece has at least one edge. -/
lemma isCycleOrEdgePiece_edgeSet_nonempty {V : Type*} [Fintype V]
    {G : SimpleGraph V} {H : G.Subgraph}
    (hH : IsCycleOrEdgePiece H.coe) :
    H.edgeSet.Nonempty := by
  obtain ⟨a, b, hab⟩ := hH.exists_adj
  exact ⟨s(a.1, b.1), hab⟩

open scoped Classical in
/-- A one-edge subgraph `G.subgraphOfAdj huv` is a valid piece. -/
lemma isCycleOrEdgePiece_subgraphOfAdj {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    IsCycleOrEdgePiece (G.subgraphOfAdj huv).coe := by
  refine IsCycleOrEdgePiece.of_unique_edge ⟨u, by simp⟩ ⟨v, by simp⟩ ?_
  intro a b
  simp only [Subgraph.coe_adj, subgraphOfAdj_adj, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
    Prod.swap_prod_mk, Subtype.ext_iff]
  tauto

open scoped Classical in
/-- The subgraph of a simple cycle walk `c.IsCycle` is a valid piece. -/
lemma isCycleOrEdgePiece_walk_toSubgraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    IsCycleOrEdgePiece c.toSubgraph.coe := by
  refine IsCycleOrEdgePiece.of_connected_deg_two c.toSubgraph_connected (fun v ↦ ?_)
  have hv : v.1 ∈ c.support := c.mem_verts_toSubgraph.mp v.2
  have hncard := hc.ncard_neighborSet_toSubgraph_eq_two hv
  have himg : Subtype.val '' (c.toSubgraph.coe.neighborSet v) = c.toSubgraph.neighborSet v.1 := by
    ext x
    simp only [Set.mem_image, mem_neighborSet, Subgraph.coe_adj, Subtype.exists]
    exact ⟨fun ⟨w, _, hadj, hEq⟩ ↦ hEq ▸ hadj, fun hadj ↦ ⟨x, hadj.snd_mem, hadj, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective] at hncard
  exact hncard

/-- Pushing a subgraph along an injective graph homomorphism induces an isomorphism on `.coe`. -/
noncomputable def subgraphMapCoeIso {U W : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    (f : G₁ →g G₂) (hf : Function.Injective f) (H : G₁.Subgraph) :
    H.coe ≃g (H.map f).coe where
  toFun x := ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y :=
    ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
  left_inv x := by
    ext1
    exact hf (Classical.choose_spec (⟨x.1, x.2, rfl⟩ : ∃ a ∈ H.verts, f a = f x.1)).2
  right_inv y := by
    ext1
    exact (Classical.choose_spec y.2).2
  map_rel_iff' {a b} := by
    simp only [Equiv.coe_fn_mk, Subgraph.coe_adj, Subgraph.map_adj, Relation.Map]
    constructor
    · rintro ⟨u, v, huv, hfu, hfv⟩
      cases hf hfu
      cases hf hfv
      exact huv
    · intro hab
      exact ⟨a.1, b.1, hab, rfl, rfl⟩

/-- `HasCycleEdgeDecomp G k` means `G` admits an edge decomposition into at most `k` cycles
and single edges. -/
def HasCycleEdgeDecomp {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  open scoped Classical in
  ∃ D : Finset G.Subgraph,
    (∀ H ∈ D, IsCycleOrEdgePiece H.coe) ∧
    G.IsDecomposition D ∧
    D.card ≤ k

namespace HasCycleEdgeDecomp

open scoped Classical in
/-- The empty graph decomposes into `0` pieces. -/
lemma bot {V : Type*} [Fintype V] : HasCycleEdgeDecomp (⊥ : SimpleGraph V) 0 := by
  refine ⟨∅, by simp, ⟨by simp, by simp⟩, by simp⟩

open scoped Classical in
/-- Monotonicity in the piece budget `k`. -/
lemma mono {V : Type*} [Fintype V] {G : SimpleGraph V} {k k' : ℕ}
    (h : HasCycleEdgeDecomp G k) (hle : k ≤ k') : HasCycleEdgeDecomp G k' := by
  obtain ⟨D, hpiece, hdec, hcard⟩ := h
  exact ⟨D, hpiece, hdec, hcard.trans hle⟩

/-- Equality of graphs transports `HasCycleEdgeDecomp`. -/
lemma congr_graph {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V} {k : ℕ}
    (h : HasCycleEdgeDecomp G₁ k) (heq : G₁ = G₂) : HasCycleEdgeDecomp G₂ k :=
  heq ▸ h

open scoped Classical in
/-- Push forward a decomposition of `H : SimpleGraph U` along an embedding `f : U ↪ V`
to `H.map f : SimpleGraph V`. -/
lemma map_emb {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph U} {k : ℕ} (f : U ↪ V) (h : HasCycleEdgeDecomp H k) :
    HasCycleEdgeDecomp (H.map f) k := by
  obtain ⟨D, hpiece, ⟨hdisj, hunion⟩, hcard⟩ := h
  let φ : H →g H.map f := ⟨f, fun hadj ↦ (map_adj_apply (f := f)).mpr hadj⟩
  have hφ : Function.Injective φ := f.injective
  refine ⟨D.image (Subgraph.map φ), ?_, ⟨?_, ?_⟩, ?_⟩
  · intro Q hQ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
    exact (hpiece P hP).of_iso (subgraphMapCoeIso φ hφ P)
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hQ₁ hQ₂
    obtain ⟨P₁, hP₁, rfl⟩ := hQ₁
    obtain ⟨P₂, hP₂, rfl⟩ := hQ₂
    have hPne : P₁ ≠ P₂ := fun hEq ↦ hne (congrArg (Subgraph.map φ) hEq)
    have hd : Disjoint P₁.edgeSet P₂.edgeSet := hdisj hP₁ hP₂ hPne
    rw [Function.onFun, Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective hφ) hd
  · ext e
    simp only [Finset.mem_image, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨Q, ⟨P, hP, rfl⟩, he⟩
      exact Subgraph.edgeSet_subset (P.map φ) he
    · intro he
      rw [SimpleGraph.edgeSet_map] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      rw [← hunion, Set.mem_iUnion₂] at he₀
      obtain ⟨P, hP, heP⟩ := he₀
      refine ⟨P.map φ, ⟨P, hP, rfl⟩, ?_⟩
      rw [Subgraph.edgeSet_map]
      exact ⟨e₀, heP, rfl⟩
  · exact Finset.card_image_le.trans hcard

/-- Graph isomorphism transports `HasCycleEdgeDecomp`. -/
lemma of_iso {U V : Type*} [Fintype U] [Fintype V]
    {G₁ : SimpleGraph U} {G₂ : SimpleGraph V} {k : ℕ} (e : G₁ ≃g G₂)
    (h : HasCycleEdgeDecomp G₁ k) : HasCycleEdgeDecomp G₂ k := by
  let emb : U ↪ V := e.toEquiv.toEmbedding
  have heq : G₁.map emb = G₂ := by
    ext u v
    simp only [SimpleGraph.map_adj, emb, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact e.map_rel_iff.mpr hab
    · intro huv
      refine ⟨e.symm u, e.symm v, ?_, e.apply_symm_apply u, e.apply_symm_apply v⟩
      exact e.symm.map_rel_iff.mpr huv
  exact (h.map_emb emb).congr_graph heq

open scoped Classical in
/-- Edge-disjoint union of two graphs adds their decomposition budgets. -/
lemma sup_disjoint {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V} {k₁ k₂ : ℕ}
    (hd : Disjoint G₁ G₂)
    (h₁ : HasCycleEdgeDecomp G₁ k₁) (h₂ : HasCycleEdgeDecomp G₂ k₂) :
    HasCycleEdgeDecomp (G₁ ⊔ G₂) (k₁ + k₂) := by
  have hde : Disjoint G₁.edgeSet G₂.edgeSet := disjoint_edgeSet.mpr hd
  obtain ⟨D₁, hp₁, ⟨hd₁, hu₁⟩, hc₁⟩ := h₁
  obtain ⟨D₂, hp₂, ⟨hd₂, hu₂⟩, hc₂⟩ := h₂
  let ι₁ : G₁ →g G₁ ⊔ G₂ := Hom.ofLE le_sup_left
  let ι₂ : G₂ →g G₁ ⊔ G₂ := Hom.ofLE le_sup_right
  have hι₁ : Function.Injective ι₁ := Function.injective_id
  have hι₂ : Function.Injective ι₂ := Function.injective_id
  have hedge₁ : ∀ P : G₁.Subgraph, (P.map ι₁).edgeSet = P.edgeSet := by
    intro P
    simp [Subgraph.edgeSet_map, ι₁]
  have hedge₂ : ∀ P : G₂.Subgraph, (P.map ι₂).edgeSet = P.edgeSet := by
    intro P
    simp [Subgraph.edgeSet_map, ι₂]
  let E₁ := D₁.image (Subgraph.map ι₁)
  let E₂ := D₂.image (Subgraph.map ι₂)
  refine ⟨E₁ ∪ E₂, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro Q hQ
    rcases Finset.mem_union.mp hQ with hQ₁ | hQ₂
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ₁
      exact (hp₁ P hP).of_iso (subgraphMapCoeIso ι₁ hι₁ P)
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ₂
      exact (hp₂ P hP).of_iso (subgraphMapCoeIso ι₂ hι₂ P)
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    rw [Finset.mem_coe, Finset.mem_union] at hQ₁ hQ₂
    rcases hQ₁ with hQ₁ | hQ₁ <;> rcases hQ₂ with hQ₂ | hQ₂
    · obtain ⟨P₁, hP₁, rfl⟩ := Finset.mem_image.mp hQ₁
      obtain ⟨P₂, hP₂, rfl⟩ := Finset.mem_image.mp hQ₂
      have hPne : P₁ ≠ P₂ := fun hEq ↦ hne (congrArg _ hEq)
      simpa [Function.onFun, hedge₁] using hd₁ hP₁ hP₂ hPne
    · obtain ⟨P₁, hP₁, rfl⟩ := Finset.mem_image.mp hQ₁
      obtain ⟨P₂, hP₂, rfl⟩ := Finset.mem_image.mp hQ₂
      change Disjoint (P₁.map ι₁).edgeSet (P₂.map ι₂).edgeSet
      rw [hedge₁, hedge₂]
      exact hde.mono (Subgraph.edgeSet_subset P₁) (Subgraph.edgeSet_subset P₂)
    · obtain ⟨P₁, hP₁, rfl⟩ := Finset.mem_image.mp hQ₁
      obtain ⟨P₂, hP₂, rfl⟩ := Finset.mem_image.mp hQ₂
      change Disjoint (P₁.map ι₂).edgeSet (P₂.map ι₁).edgeSet
      rw [hedge₂, hedge₁]
      exact hde.symm.mono (Subgraph.edgeSet_subset P₁) (Subgraph.edgeSet_subset P₂)
    · obtain ⟨P₁, hP₁, rfl⟩ := Finset.mem_image.mp hQ₁
      obtain ⟨P₂, hP₂, rfl⟩ := Finset.mem_image.mp hQ₂
      have hPne : P₁ ≠ P₂ := fun hEq ↦ hne (congrArg _ hEq)
      simpa [Function.onFun, hedge₂] using hd₂ hP₁ hP₂ hPne
  · ext e
    simp only [Finset.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨Q, hQ, he⟩
      exact Subgraph.edgeSet_subset Q he
    · intro he
      rw [edgeSet_sup, Set.mem_union] at he
      rcases he with he₁ | he₂
      · rw [← hu₁, Set.mem_iUnion₂] at he₁
        obtain ⟨P, hP, heP⟩ := he₁
        exact ⟨P.map ι₁, Or.inl (Finset.mem_image_of_mem _ hP), by rwa [hedge₁]⟩
      · rw [← hu₂, Set.mem_iUnion₂] at he₂
        obtain ⟨P, hP, heP⟩ := he₂
        exact ⟨P.map ι₂, Or.inr (Finset.mem_image_of_mem _ hP), by rwa [hedge₂]⟩
  · calc
      (E₁ ∪ E₂).card ≤ E₁.card + E₂.card := Finset.card_union_le E₁ E₂
      _ ≤ D₁.card + D₂.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ k₁ + k₂ := add_le_add hc₁ hc₂

open scoped Classical in
/-- Finite pairwise edge-disjoint supremum of graphs sums their decomposition budgets. -/
lemma biSup_disjoint {V ι : Type*} [Fintype V] (I : Finset ι)
    (G : ι → SimpleGraph V) (k : ι → ℕ)
    (hdisj : (I : Set ι).PairwiseDisjoint G)
    (hdecomp : ∀ i ∈ I, HasCycleEdgeDecomp (G i) (k i)) :
    HasCycleEdgeDecomp (⨆ i ∈ I, G i) (∑ i ∈ I, k i) := by
  induction I using Finset.induction_on with
  | empty =>
    simpa using bot (V := V)
  | @insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have hs_disj : (s : Set ι).PairwiseDisjoint G :=
      hdisj.subset (Finset.subset_insert a s)
    have ha_disj : Disjoint (G a) (⨆ i ∈ s, G i) := by
      rw [disjoint_iff_inf_le]
      intro u v ⟨hadj_a, hadj_s⟩
      rw [iSup_adj] at hadj_s
      obtain ⟨i, hadj_is⟩ := hadj_s
      rw [iSup_adj] at hadj_is
      obtain ⟨his, hadj_i⟩ := hadj_is
      have hne : a ≠ i := fun hEq ↦ ha (hEq ▸ his)
      have hd_ai : Disjoint (G a) (G i) :=
        hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem his) hne
      exact disjoint_iff_inf_le.mp hd_ai ⟨hadj_a, hadj_i⟩
    exact sup_disjoint ha_disj
      (hdecomp a (Finset.mem_insert_self a s))
      (ih hs_disj (fun i hi ↦ hdecomp i (Finset.mem_insert_of_mem hi)))

open scoped Classical in
/-- Any finite graph decomposes into `G.edgeFinset.card` single edges. -/
lemma of_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasCycleEdgeDecomp G G.edgeFinset.card := by
  have hmk_out : ∀ e : Sym2 V, s((Quot.out e).1, (Quot.out e).2) = e := fun e ↦ Quot.out_eq e
  let mkSub : {e : Sym2 V // e ∈ G.edgeFinset} → G.Subgraph := fun x ↦
    have hadj : G.Adj (Quot.out x.1).1 (Quot.out x.1).2 := by
      rw [← G.mem_edgeSet, hmk_out x.1]
      exact mem_edgeFinset.mp x.2
    G.subgraphOfAdj hadj
  have hmk_edgeSet : ∀ x : {e : Sym2 V // e ∈ G.edgeFinset}, (mkSub x).edgeSet = {x.1} := by
    intro x
    simp only [mkSub, edgeSet_subgraphOfAdj, hmk_out x.1]
  let D : Finset G.Subgraph := Finset.univ.image mkSub
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hH
    exact isCycleOrEdgePiece_subgraphOfAdj _
  · intro H₁ hH₁ H₂ hH₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hH₁ hH₂
    obtain ⟨x₁, -, rfl⟩ := hH₁
    obtain ⟨x₂, -, rfl⟩ := hH₂
    have hxne : x₁.1 ≠ x₂.1 := fun hEq ↦ hne (congrArg mkSub (Subtype.ext hEq))
    rw [Function.onFun, hmk_edgeSet, hmk_edgeSet, Set.disjoint_singleton]
    exact hxne
  · ext e
    simp only [D, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨H, ⟨x, rfl⟩, he⟩
      exact Subgraph.edgeSet_subset (mkSub x) he
    · intro he
      have hef : e ∈ G.edgeFinset := mem_edgeFinset.mpr he
      let x : {e' : Sym2 V // e' ∈ G.edgeFinset} := ⟨e, hef⟩
      refine ⟨mkSub x, ⟨x, rfl⟩, ?_⟩
      rw [hmk_edgeSet x]
      exact Set.mem_singleton e
  · calc
      D.card ≤ (Finset.univ : Finset {e : Sym2 V // e ∈ G.edgeFinset}).card := Finset.card_image_le
      _ = G.edgeFinset.card := by simp

open scoped Classical in
/-- The spanning graph of a simple cycle walk decomposes into `1` piece. -/
lemma of_walk_isCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    HasCycleEdgeDecomp c.toSubgraph.spanningCoe 1 := by
  let C := c.toSubgraph.spanningCoe
  let P : C.Subgraph :=
    { verts := c.toSubgraph.verts
      Adj := c.toSubgraph.Adj
      adj_sub := fun h ↦ h
      edge_vert := c.toSubgraph.edge_vert
      symm := c.toSubgraph.symm }
  have hiso : c.toSubgraph.coe ≃g P.coe :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨{P}, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro H hH
    rw [Finset.mem_singleton] at hH
    subst hH
    exact (isCycleOrEdgePiece_walk_toSubgraph hc).of_iso hiso
  · simp
  · ext e
    induction e with
    | h a b =>
      simp [P, C, Walk.adj_toSubgraph_iff_mem_edges]

/-- Peeling one simple cycle `c` from `G` adds `1` to the decomposition budget of the remainder. -/
lemma peel_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) {k : ℕ}
    (hrem : HasCycleEdgeDecomp (G \ c.toSubgraph.spanningCoe) k) :
    HasCycleEdgeDecomp G (k + 1) := by
  have hle : c.toSubgraph.spanningCoe ≤ G := by
    intro a b hab
    exact c.toSubgraph.adj_sub hab
  have hd : Disjoint (G \ c.toSubgraph.spanningCoe) c.toSubgraph.spanningCoe :=
    disjoint_sdiff_self_left
  have hsup : (G \ c.toSubgraph.spanningCoe) ⊔ c.toSubgraph.spanningCoe = G :=
    sdiff_sup_cancel hle
  exact (sup_disjoint hd hrem (of_walk_isCycle hc)).congr_graph hsup

end HasCycleEdgeDecomp

open scoped Classical in
/-- An `r`-degenerate graph on `V` has at most `r * |V|` edges. -/
lemma card_edgeFinset_le_of_isDegenerate {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ} (hdeg : G.IsDegenerate r) :
    G.edgeFinset.card ≤ r * Fintype.card V := by
  suffices ∀ s : Finset V,
      (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ s)).card ≤ r * s.card by
    simpa using this Finset.univ
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨v, hvs, hvdeg⟩ := hdeg s hs
      let s' := s.erase v
      have hs'_card : s'.card + 1 = s.card := Finset.card_erase_add_one hvs
      have hs'_lt : s' ⊂ s := Finset.erase_ssubset hvs
      let Es := G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ s)
      let Es' := G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ s')
      let Ev := (G.neighborsWithin s v).image (fun u ↦ s(v, u))
      have hsub : Es ⊆ Es' ∪ Ev := by
        intro e he
        simp only [Es, Finset.mem_filter, mem_edgeFinset] at he
        rcases he with ⟨heG, hes⟩
        induction e with
        | h a b =>
          rw [mem_edgeSet] at heG
          have ha : a ∈ s := hes a (Sym2.mem_mk_left a b)
          have hb : b ∈ s := hes b (Sym2.mem_mk_right a b)
          by_cases hav : a = v
          · subst hav
            apply Finset.mem_union_right
            refine Finset.mem_image.mpr ⟨b, ?_, rfl⟩
            simp [neighborsWithin, hb, heG]
          · by_cases hbv : b = v
            · subst hbv
              apply Finset.mem_union_right
              refine Finset.mem_image.mpr ⟨a, ?_, Sym2.eq_swap⟩
              simp [neighborsWithin, ha, heG.symm]
            · apply Finset.mem_union_left
              simp only [Es', Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
              refine ⟨heG, fun x hx ↦ ?_⟩
              rcases Sym2.mem_iff.mp hx with rfl | rfl
              · exact Finset.mem_erase.mpr ⟨hav, ha⟩
              · exact Finset.mem_erase.mpr ⟨hbv, hb⟩
      calc
        Es.card ≤ (Es' ∪ Ev).card := Finset.card_le_card hsub
        _ ≤ Es'.card + Ev.card := Finset.card_union_le Es' Ev
        _ ≤ r * s'.card + (G.neighborsWithin s v).card :=
            add_le_add (ih s' hs'_lt) Finset.card_image_le
        _ ≤ r * s'.card + r := Nat.add_le_add_left hvdeg (r * s'.card)
        _ = r * (s'.card + 1) := by ring
        _ = r * s.card := by rw [hs'_card]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      have hempty : G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ (∅ : Finset V)) = ∅ := by
        ext e
        induction e with
        | h a b =>
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ hmem
          exact hmem a (Sym2.mem_mk_left a b)
      rw [hempty]
      simp

/-- Every `r`-degenerate graph decomposes into at most `r * |V|` single edges. -/
lemma HasCycleEdgeDecomp.of_isDegenerate {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ} (hdeg : G.IsDegenerate r) :
    HasCycleEdgeDecomp G (r * Fintype.card V) :=
  (HasCycleEdgeDecomp.of_card_edgeFinset G).mono (card_edgeFinset_le_of_isDegenerate hdeg)

end Erdos184Proof

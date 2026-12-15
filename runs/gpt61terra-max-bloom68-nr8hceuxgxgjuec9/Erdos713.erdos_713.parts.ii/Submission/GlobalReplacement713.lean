import Mathlib

/-!
# A vertex-replacement constraint for graph extremizers

This file does not import `Submission.Spec`.  It formalizes the finite graph
part of an independent stability/model-theory investigation.  Copies are
ordinary edge-preserving injections, not induced copies.
-/

open SimpleGraph Finset

namespace Erdos713StabilityExtremality

universe u v

/-- Changing only edges at one vertex changes the total edge count by
exactly the change in its degree. -/
theorem vertex_replacement_edge_degree_balance {V : Type u} [Fintype V]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj] (v : V)
    (hoff : ∀ a b, a ≠ v → b ≠ v → (G'.Adj a b ↔ G.Adj a b)) :
    G'.degree v + G.edgeFinset.card = G.degree v + G'.edgeFinset.card := by
  classical
  have hDel : G'.deleteIncidenceSet v = G.deleteIncidenceSet v := by
    ext a b
    simp only [SimpleGraph.deleteIncidenceSet_adj]
    constructor
    · rintro ⟨h, ha, hb⟩
      exact ⟨(hoff a b ha hb).1 h, ha, hb⟩
    · rintro ⟨h, ha, hb⟩
      exact ⟨(hoff a b ha hb).2 h, ha, hb⟩
  have hcount' := G'.card_edgeFinset_deleteIncidenceSet v
  have hcount := G.card_edgeFinset_deleteIncidenceSet v
  have hsets : (G'.deleteIncidenceSet v).edgeFinset =
      (G.deleteIncidenceSet v).edgeFinset := SimpleGraph.edgeFinset_inj.mpr hDel
  have hcards := congrArg Finset.card hsets
  have hdegree' := G'.degree_le_card_edgeFinset v
  have hdegree := G.degree_le_card_edgeFinset v
  omega

/-- Exact global extremality implies one-vertex exchange optimality.  The
competitor may change all edges incident with `v`, not merely add edges. -/
theorem degree_le_of_vertex_replacement {V : Type u} {W : Type v}
    [Fintype V] (H : SimpleGraph W) (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (v : V)
    (hExt : G.IsExtremal H.Free) (hFree : H.Free G')
    (hoff : ∀ a b, a ≠ v → b ≠ v → (G'.Adj a b ↔ G.Adj a b)) :
    G'.degree v ≤ G.degree v := by
  have hbalance := vertex_replacement_edge_degree_balance G G' v hoff
  have hedge := hExt.2 hFree
  omega

/-- The same exchange with an explicit global edge-deficit allowance. -/
theorem degree_add_edges_le_extremal_of_vertex_replacement {V : Type u} {W : Type v}
    [Fintype V] (H : SimpleGraph W) (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (v : V)
    (hFree : H.Free G')
    (hoff : ∀ a b, a ≠ v → b ≠ v → (G'.Adj a b ↔ G.Adj a b)) :
    G'.degree v + G.edgeFinset.card ≤ G.degree v + extremalNumber (Fintype.card V) H := by
  have hbalance := vertex_replacement_edge_degree_balance G G' v hoff
  have hedge := SimpleGraph.card_edgeFinset_le_extremalNumber hFree
  omega

/-- Replace all edges at `v` by edges from `v` to `T`.  Even when `v ∈ T`,
the construction is loop-free; the useful case below assumes `v ∉ T`. -/
def replaceAt {V : Type u} (G : SimpleGraph V) (v : V) (T : Set V) : SimpleGraph V where
  Adj a b := (a = v ∧ b ∈ T ∧ b ≠ v) ∨ (b = v ∧ a ∈ T ∧ a ≠ v) ∨
    (a ≠ v ∧ b ≠ v ∧ G.Adj a b)
  symm.symm := by
    intro a b h
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2.symm⟩)
  loopless.irrefl := by
    intro a h
    rcases h with h | h | h
    · exact h.2.2 h.1
    · exact h.2.2 h.1
    · exact G.loopless.irrefl a h.2.2

@[simp] theorem replaceAt_adj_vertex {V : Type u} (G : SimpleGraph V)
    (v w : V) (T : Set V) :
    (replaceAt G v T).Adj v w ↔ w ∈ T ∧ w ≠ v := by
  simp [replaceAt]

@[simp] theorem replaceAt_adj_off {V : Type u} (G : SimpleGraph V)
    (v a b : V) (T : Set V) (ha : a ≠ v) (hb : b ≠ v) :
    (replaceAt G v T).Adj a b ↔ G.Adj a b := by
  simp [replaceAt, ha, hb]

/-- Replacing a vertex by any `H`-free neighborhood cannot increase its
degree.  This is strictly stronger than merely demanding edge-saturation. -/
theorem neighbor_replacement_le {V : Type u} {W : Type v} [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (hExt : G.IsExtremal H.Free) (T : Finset V) (hv : v ∉ T)
    (hFree : H.Free (replaceAt G v (↑T : Set V))) : T.card ≤ G.degree v := by
  classical
  let G' := replaceAt G v (↑T : Set V)
  have hoff : ∀ a b, a ≠ v → b ≠ v → (G'.Adj a b ↔ G.Adj a b) := by
    intro a b ha hb
    exact replaceAt_adj_off G v a b T ha hb
  have hnb : G'.neighborFinset v = T := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, G', replaceAt_adj_vertex, Finset.mem_coe]
    constructor
    · exact And.left
    · intro hw
      exact ⟨hw, fun h => hv (h ▸ hw)⟩
  have hdeg : G'.degree v = T.card := by
    rw [← G'.card_neighborFinset_eq_degree, hnb]
  have h := degree_le_of_vertex_replacement H G G' v hExt hFree hoff
  simpa [hdeg] using h

/-- A rooted obstruction consists of an edge-preserving injection of `H-w`
into `G-v`, together with the demand that all images of `w`'s neighbors lie
in `T`.  We use an injection of all of `H`, sending `w` to `v`, so that no
subtype extension lemma is required. -/
def RootedObstacle {V : Type u} {W : Type v} (H : SimpleGraph W)
    (G : SimpleGraph V) (v : V) (T : Set V) : Prop :=
  ∃ (w : W) (f : W ↪ V), f w = v ∧
    (∀ a b, a ≠ w → b ≠ w → H.Adj a b → G.Adj (f a) (f b)) ∧
    (∀ a, H.Adj w a → f a ∈ T)

/-- Every rooted obstruction gives a forbidden copy after the replacement. -/
theorem obstacle_gives_copy {V : Type u} {W : Type v} (H : SimpleGraph W)
    (G : SimpleGraph V) (v : V) (T : Set V) (h : RootedObstacle H G v T) :
    H ⊑ replaceAt G v T := by
  classical
  obtain ⟨w, f, hw, hoff, hnb⟩ := h
  let hom : H →g replaceAt G v T := {
    toFun := f
    map_rel' := by
      intro a b hab
      by_cases ha : a = w
      · subst a
        have hfb : f b ≠ v := by
          intro hb
          apply hab.ne'
          exact f.injective (hb.trans hw.symm)
        have hnew := (replaceAt_adj_vertex G v (f b) T).2 ⟨hnb b hab, hfb⟩
        simpa [hw] using hnew
      · by_cases hb : b = w
        · subst b
          have hfa : f a ≠ v := by
            intro heq
            exact ha (f.injective (heq.trans hw.symm))
          have hnew := (replaceAt_adj_vertex G v (f a) T).2 ⟨hnb a hab.symm, hfa⟩
          simpa [hw] using hnew.symm
        · have hfa : f a ≠ v := by
            intro heq
            exact ha (f.injective (heq.trans hw.symm))
          have hfb : f b ≠ v := by
            intro heq
            exact hb (f.injective (heq.trans hw.symm))
          exact (replaceAt_adj_off G v (f a) (f b) T hfa hfb).2 (hoff a b ha hb hab)
  }
  exact ⟨⟨hom, f.injective⟩⟩

/-- Any copy created by vertex replacement either existed already or has
a rooted obstruction at the replaced vertex. -/
theorem copy_old_or_obstacle {V : Type u} {W : Type v} (H : SimpleGraph W)
    (G : SimpleGraph V) (v : V) (T : Set V) (h : H ⊑ replaceAt G v T) :
    H ⊑ G ∨ RootedObstacle H G v T := by
  classical
  obtain ⟨f⟩ := h
  by_cases hw : ∃ w, f w = v
  · obtain ⟨w, hw⟩ := hw
    right
    refine ⟨w, f.toEmbedding, hw, ?_, ?_⟩
    · intro a b ha hb hab
      have hfa : f a ≠ v := by
        intro heq
        exact ha (f.injective (heq.trans hw.symm))
      have hfb : f b ≠ v := by
        intro heq
        exact hb (f.injective (heq.trans hw.symm))
      exact (replaceAt_adj_off G v (f a) (f b) T hfa hfb).1 (f.toHom.map_rel hab)
    · intro a ha
      have he : (replaceAt G v T).Adj v (f a) := by
        simpa [hw] using (f.toHom.map_rel ha)
      exact ((replaceAt_adj_vertex G v (f a) T).1 he).1
  · left
    let hom : H →g G := {
      toFun := f
      map_rel' := by
        intro a b hab
        have hfa : f a ≠ v := fun heq => hw ⟨a, heq⟩
        have hfb : f b ≠ v := fun heq => hw ⟨b, heq⟩
        exact (replaceAt_adj_off G v (f a) (f b) T hfa hfb).1 (f.toHom.map_rel hab)
    }
    exact ⟨⟨hom, f.injective⟩⟩

/-- The exact forbidden-root characterization of feasible new neighborhoods. -/
theorem free_replaceAt_iff {V : Type u} {W : Type v} (H : SimpleGraph W)
    (G : SimpleGraph V) (v : V) (T : Set V) (hFree : H.Free G) :
    H.Free (replaceAt G v T) ↔ ¬ RootedObstacle H G v T := by
  constructor
  · intro hfree hobs
    exact hfree (obstacle_gives_copy H G v T hobs)
  · intro hn hcopy
    rcases copy_old_or_obstacle H G v T hcopy with hold | hobs
    · exact hFree hold
    · exact hn hobs

/-- Restoring the old neighborhood restores the graph. -/
theorem replaceAt_original_neighbor {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    replaceAt G v (↑(G.neighborFinset v) : Set V) = G := by
  classical
  ext a b
  by_cases ha : a = v
  · subst a
    simp only [replaceAt_adj_vertex, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    exact ⟨And.left, fun h => ⟨h, h.ne'⟩⟩
  · by_cases hb : b = v
    · subst b
      rw [SimpleGraph.adj_comm (G := replaceAt G v _), SimpleGraph.adj_comm (G := G)]
      simp only [replaceAt_adj_vertex, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
      exact ⟨And.left, fun h => ⟨h, h.ne'⟩⟩
    · exact replaceAt_adj_off G v a b _ ha hb

/-- In an arbitrary `H`-free graph, a rooted-link-independent replacement can
improve the degree by at most the graph's global extremal edge deficit. -/
theorem rooted_independence_le_degree_add_defect
    {V : Type u} {W : Type v} [Fintype V] (H : SimpleGraph W)
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hFree : H.Free G)
    (T : Finset V) (hv : v ∉ T) (hno : ¬ RootedObstacle H G v (↑T : Set V)) :
    T.card ≤ G.degree v + (extremalNumber (Fintype.card V) H - G.edgeFinset.card) := by
  classical
  let G' := replaceAt G v (↑T : Set V)
  have hFree' : H.Free G' := (free_replaceAt_iff H G v (↑T : Set V) hFree).2 hno
  have hoff : ∀ a b, a ≠ v → b ≠ v → (G'.Adj a b ↔ G.Adj a b) := by
    intro a b ha hb
    exact replaceAt_adj_off G v a b T ha hb
  have hnb : G'.neighborFinset v = T := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, G', replaceAt_adj_vertex, Finset.mem_coe]
    constructor
    · exact And.left
    · intro hw
      exact ⟨hw, fun h => hv (h ▸ hw)⟩
  have hdeg : G'.degree v = T.card := by
    rw [← G'.card_neighborFinset_eq_degree, hnb]
  have hmain := degree_add_edges_le_extremal_of_vertex_replacement H G G' v hFree' hoff
  have hbound := SimpleGraph.card_edgeFinset_le_extremalNumber hFree
  omega


/-- For an exact `H`-extremizer, the original neighborhood is a maximum
independent set in the rooted forbidden-link hypergraph. -/
theorem extremal_neighborhood_maximizes_rooted_independence
    {V : Type u} {W : Type v} [Fintype V] (H : SimpleGraph W)
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hExt : G.IsExtremal H.Free) :
    ¬ RootedObstacle H G v (↑(G.neighborFinset v) : Set V) ∧
    ∀ T : Finset V, v ∉ T → ¬ RootedObstacle H G v (↑T : Set V) →
      T.card ≤ G.degree v := by
  classical
  constructor
  · have hfree : H.Free (replaceAt G v (↑(G.neighborFinset v) : Set V)) := by
      rw [replaceAt_original_neighbor]
      exact hExt.prop
    exact (free_replaceAt_iff H G v _ hExt.prop).1 hfree
  · intro T hv hno
    have hfree := (free_replaceAt_iff H G v (↑T : Set V) hExt.prop).2 hno
    exact neighbor_replacement_le H G v hExt T hv hfree

/-- The rooted forbidden-link hypergraph, represented as a finite family of
finite subsets of the original vertex type.  Every hyperedge is the image of
the forbidden root's neighborhood under an embedding of the other vertices. -/
noncomputable def rootedLinks {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (G : SimpleGraph V) (v : V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun S =>
    ∃ (w : W) (f : W ↪ V), f w = v ∧
      (∀ a b, a ≠ w → b ≠ w → H.Adj a b → G.Adj (f a) (f b)) ∧
      S = (H.neighborFinset w).image f

open scoped Classical in
@[simp] theorem mem_rootedLinks {V : Type u} {W : Type v}
    [Fintype V] [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (G : SimpleGraph V) (v : V) (S : Finset V) :
    S ∈ rootedLinks H G v ↔
      ∃ (w : W) (f : W ↪ V), f w = v ∧
        (∀ a b, a ≠ w → b ≠ w → H.Adj a b → G.Adj (f a) (f b)) ∧
        S = (H.neighborFinset w).image f := by
  classical
  simp [rootedLinks]

/-- `T` is independent in the link hypergraph exactly when it does not
contain a rooted obstruction. -/
theorem rootedObstacle_iff_link_subset {V : Type u} {W : Type v}
    [Fintype V] [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (G : SimpleGraph V) (v : V) (T : Finset V) :
    RootedObstacle H G v (↑T : Set V) ↔
      ∃ S ∈ rootedLinks H G v, S ⊆ T := by
  classical
  constructor
  · rintro ⟨w, f, hw, hoff, hnb⟩
    refine ⟨(H.neighborFinset w).image f, ?_, ?_⟩
    · exact (mem_rootedLinks H G v _).2 ⟨w, f, hw, hoff, rfl⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact hnb a (SimpleGraph.mem_neighborFinset H w a |>.1 ha)
  · rintro ⟨S, hS, hsub⟩
    obtain ⟨w, f, hw, hoff, rfl⟩ := (mem_rootedLinks H G v S).1 hS
    refine ⟨w, f, hw, hoff, ?_⟩
    intro a ha
    exact hsub (Finset.mem_image.mpr ⟨a, (SimpleGraph.mem_neighborFinset H w a).2 ha, rfl⟩)

/-- An exact extremizer has at least `n-1-degree(v)` distinct rooted links.
This finite consequence also follows from edge-saturation; the preceding
maximum-independent-set assertion is strictly stronger. -/
theorem rootedLinks_card_lower {V : Type u} {W : Type v}
    [Fintype V] [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hExt : G.IsExtremal H.Free) :
    Fintype.card V ≤ (rootedLinks H G v).card + G.degree v + 1 := by
  classical
  let L := rootedLinks H G v
  have hnb := (extremal_neighborhood_maximizes_rooted_independence H G v hExt).1
  have hnonempty : ∀ S ∈ L, S.Nonempty := by
    intro S hS
    by_contra h
    have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hsub : S ⊆ G.neighborFinset v := by simp [hS0]
    exact hnb ((rootedObstacle_iff_link_subset H G v (G.neighborFinset v)).2 ⟨S, hS, hsub⟩)
  let pick : {S : Finset V // S ∈ L} → V := fun S => Classical.choose (hnonempty S.1 S.2)
  let P : Finset V := L.attach.image pick
  have hPcard : P.card ≤ L.card := by
    calc
      P.card ≤ L.attach.card := Finset.card_image_le
      _ = L.card := by simp
  have hhit : ∀ S ∈ L, ∃ x, x ∈ S ∧ x ∈ P := by
    intro S hS
    let x : {S : Finset V // S ∈ L} := ⟨S, hS⟩
    refine ⟨pick x, Classical.choose_spec (hnonempty S hS), ?_⟩
    exact Finset.mem_image.mpr ⟨x, Finset.mem_attach L x, rfl⟩
  let A : Finset V := Finset.univ.erase v
  let T : Finset V := A \ P
  have hv : v ∉ T := by simp [T, A]
  have hno : ¬ RootedObstacle H G v (↑T : Set V) := by
    intro h
    obtain ⟨S, hS, hsub⟩ := (rootedObstacle_iff_link_subset H G v T).1 h
    obtain ⟨x, hxS, hxP⟩ := hhit S hS
    have hxT := hsub hxS
    exact (Finset.mem_sdiff.mp hxT).2 hxP
  have hTd := (extremal_neighborhood_maximizes_rooted_independence H G v hExt).2 T hv hno
  have hAcard : A.card ≤ T.card + P.card := Finset.card_le_card_sdiff_add_card
  have hcardV : A.card + 1 = Fintype.card V := by
    have hc : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    simp only [A, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    omega
  have hL : L.card = (rootedLinks H G v).card := rfl
  omega




end Erdos713StabilityExtremality

#print axioms Erdos713StabilityExtremality.vertex_replacement_edge_degree_balance
#print axioms Erdos713StabilityExtremality.degree_le_of_vertex_replacement
#print axioms Erdos713StabilityExtremality.degree_add_edges_le_extremal_of_vertex_replacement
#print axioms Erdos713StabilityExtremality.neighbor_replacement_le
#print axioms Erdos713StabilityExtremality.free_replaceAt_iff
#print axioms Erdos713StabilityExtremality.rooted_independence_le_degree_add_defect
#print axioms Erdos713StabilityExtremality.extremal_neighborhood_maximizes_rooted_independence
#print axioms Erdos713StabilityExtremality.rootedObstacle_iff_link_subset
#print axioms Erdos713StabilityExtremality.rootedLinks_card_lower

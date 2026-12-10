import Submission.Basic

/-!
# Binary cuts and edge-bipartization cost

The minimum in `cost` is attained.  On finite graphs it vanishes exactly for bipartite
graphs and is monotone under injective graph homomorphisms.  The API also treats
restrictions to components and the endpoints of monochromatic edges.
-/

namespace BipartiteProfile

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

@[simp] theorem badGraph_adj (G : SimpleGraph V) (b : V → Bool) (x y : V) :
    (badGraph G b).Adj x y ↔ G.Adj x y ∧ b x = b y := Iff.rfl

theorem badGraph_le (G : SimpleGraph V) (b : V → Bool) : badGraph G b ≤ G :=
  fun _ _ h => h.1

@[simp] theorem badGraph_induce (G : SimpleGraph V) (b : V → Bool) (S : Set V) :
    badGraph (G.induce S) (fun x => b x.val) = (badGraph G b).induce S := by
  ext x y
  rfl

/-- The number of elements is unchanged by an injective map of unordered pairs. -/
theorem sym2_ncard_image (f : V → W) (hf : Function.Injective f) (E : Set (Sym2 V)) :
    (Sym2.map f '' E).ncard = E.ncard :=
  Set.ncard_image_of_injective E (Sym2.map.injective hf)

/-- Useful when an edge set is transported into a larger vertex type. -/
theorem sym2_ncard_le_of_mapsTo (f : V → W) (hf : Function.Injective f)
    {E : Set (Sym2 V)} {F : Set (Sym2 W)} (hF : F.Finite)
    (h : ∀ e ∈ E, Sym2.map f e ∈ F) : E.ncard ≤ F.ncard :=
  Set.ncard_le_ncard_of_injOn (Sym2.map f) h (Sym2.map.injective hf).injOn hF

theorem cost_le_defect (G : SimpleGraph V) (b : V → Bool) : cost G ≤ defect G b :=
  csInf_le' ⟨b, rfl⟩

theorem exists_optimal (G : SimpleGraph V) : ∃ b : V → Bool, defect G b = cost G := by
  change sInf (Set.range (defect G)) ∈ Set.range (defect G)
  exact csInf_mem ⟨_, ⟨fun _ => false, rfl⟩⟩

theorem badGraph_eq_bot_iff (G : SimpleGraph V) (b : V → Bool) :
    badGraph G b = ⊥ ↔ ∀ ⦃x y : V⦄, G.Adj x y → b x ≠ b y := by
  constructor
  · intro h x y hxy hEq
    have : (badGraph G b).Adj x y := ⟨hxy, hEq⟩
    simp only [h, SimpleGraph.bot_adj] at this
  · intro h
    apply le_bot_iff.mp
    intro x y hxy
    exact (h hxy.1 hxy.2).elim

/-- Zero defect means that the given cut is a proper binary coloring. -/
theorem defect_zero_iff [Finite V] (G : SimpleGraph V) (b : V → Bool) :
    defect G b = 0 ↔ ∀ ⦃x y : V⦄, G.Adj x y → b x ≠ b y := by
  rw [defect, Set.ncard_eq_zero, SimpleGraph.edgeSet_eq_empty, badGraph_eq_bot_iff]

/-- Bridge from the library's `Fin 2` colorings to Boolean assignments. -/
theorem isBipartite_iff_exists_bool (G : SimpleGraph V) :
    G.IsBipartite ↔ ∃ b : V → Bool, ∀ ⦃x y : V⦄, G.Adj x y → b x ≠ b y := by
  constructor
  · rintro ⟨c⟩
    exact ⟨fun x => finTwoEquiv (c x), fun _ _ h heq =>
      c.valid h (finTwoEquiv.injective heq)⟩
  · rintro ⟨b, hb⟩
    exact ⟨Coloring.mk (fun x => finTwoEquiv.symm (b x))
      (fun h heq => hb h (finTwoEquiv.symm.injective heq))⟩

theorem isBipartite_iff_boolColoring (G : SimpleGraph V) :
    G.IsBipartite ↔ Nonempty (G.Coloring Bool) := by
  rw [isBipartite_iff_exists_bool]
  exact ⟨fun ⟨b, hb⟩ => ⟨Coloring.mk b (fun h => hb h)⟩, fun ⟨c⟩ => ⟨c, fun _ _ => c.valid⟩⟩

theorem cost_zero_iff_bipartite [Finite V] (G : SimpleGraph V) :
    cost G = 0 ↔ G.IsBipartite := by
  rw [isBipartite_iff_exists_bool]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := exists_optimal G
    exact ⟨b, (defect_zero_iff G b).mp (hb.trans h)⟩
  · rintro ⟨b, hb⟩
    exact Nat.eq_zero_of_le_zero ((cost_le_defect G b).trans_eq
      ((defect_zero_iff G b).mpr hb))

/-- Pulling back a binary assignment also gives a homomorphism of its bad graphs. -/
def badGraphHom {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (b : W → Bool) :
    badGraph G (b ∘ f) →g badGraph H b where
  toFun := f
  map_rel' h := ⟨f.map_adj h.1, h.2⟩

theorem defect_mono_injectiveHom [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (b : W → Bool) :
    defect G (b ∘ f) ≤ defect H b := by
  exact sym2_ncard_le_of_mapsTo f hf (Set.toFinite _)
    (fun _ he => (badGraphHom f b).map_mem_edgeSet he)

theorem cost_mono_injectiveHom [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) : cost G ≤ cost H := by
  obtain ⟨b, hb⟩ := exists_optimal H
  exact (cost_le_defect G (b ∘ f)).trans ((defect_mono_injectiveHom f hf b).trans_eq hb)

theorem iso_cost [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : cost G = cost H :=
  le_antisymm (cost_mono_injectiveHom f.toHom f.injective)
    (cost_mono_injectiveHom f.symm.toHom f.symm.injective)

theorem cost_mono [Finite V] {G H : SimpleGraph V} (h : G ≤ H) : cost G ≤ cost H :=
  cost_mono_injectiveHom (Hom.ofLE h) Function.injective_id

theorem induce_mono [Finite V] (G : SimpleGraph V) (S : Set V) :
    cost (G.induce S) ≤ cost G :=
  cost_mono_injectiveHom (Embedding.induce S).toHom Subtype.val_injective

theorem induce_mono_set (G : SimpleGraph V) {S T : Set V} [Finite T] (h : S ⊆ T) :
    cost (G.induce S) ≤ cost (G.induce T) :=
  cost_mono_injectiveHom (G.induceHomOfLE h).toHom (G.induceHomOfLE h).injective

theorem defect_induce_le [Finite V] (G : SimpleGraph V) (b : V → Bool) (S : Set V) :
    defect (G.induce S) (fun x => b x.val) ≤ defect G b :=
  defect_mono_injectiveHom (Embedding.induce S).toHom Subtype.val_injective b

/-- A finite set of edges whose deletion makes a graph bipartite bounds its cost.
The deleted set need not itself consist of edges of the graph. -/
theorem cost_le_ncard_of_deleteEdges_bipartite (G : SimpleGraph V) {E : Set (Sym2 V)}
    (hE : E.Finite) (h : (G.deleteEdges E).IsBipartite) : cost G ≤ E.ncard := by
  obtain ⟨b, hb⟩ := (isBipartite_iff_exists_bool _).mp h
  refine (cost_le_defect G b).trans (Set.ncard_le_ncard ?_ hE)
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    by_contra hn
    exact hb (SimpleGraph.deleteEdges_adj.mpr ⟨he.1, hn⟩) he.2

/-- A proper Boolean cut on a subgraph can be extended to all ambient vertices. -/
theorem subgraph_isBipartite_iff_exists_bool {G : SimpleGraph V} (A : G.Subgraph) :
    A.coe.IsBipartite ↔ ∃ b : V → Bool, ∀ ⦃x y : V⦄, A.Adj x y → b x ≠ b y := by
  classical
  rw [isBipartite_iff_exists_bool]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun x => if hx : x ∈ A.verts then c ⟨x, hx⟩ else false, ?_⟩
    intro x y hxy
    simpa only [dif_pos (A.edge_vert hxy), dif_pos (A.edge_vert hxy.symm)] using hc hxy.coe
  · rintro ⟨b, hb⟩
    exact ⟨fun x => b x.val, fun _ _ h => hb h⟩

theorem subgraph_edgeSet_ncard {G : SimpleGraph V} (A : G.Subgraph) :
    A.coe.edgeSet.ncard = A.edgeSet.ncard := by
  rw [← A.image_coe_edgeSet_coe]
  exact (sym2_ncard_image Subtype.val Subtype.val_injective _).symm

theorem cost_subgraph_mono [Finite V] {G : SimpleGraph V} (A : G.Subgraph) :
    cost A.coe ≤ cost G :=
  cost_mono_injectiveHom A.hom Subtype.val_injective

/-- Subgraph version of the deletion bound, with edges counted in the ambient type. -/
theorem cost_subgraph_le_ncard_of_deleteEdges_bipartite {G : SimpleGraph V}
    (A : G.Subgraph) {E : Set (Sym2 V)} (hE : E.Finite)
    (h : (A.deleteEdges E).coe.IsBipartite) : cost A.coe ≤ E.ncard := by
  obtain ⟨b, hb⟩ := (subgraph_isBipartite_iff_exists_bool _).mp h
  refine (cost_le_defect A.coe (fun x => b x.val)).trans
    (sym2_ncard_le_of_mapsTo Subtype.val Subtype.val_injective hE ?_)
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    by_contra hn
    exact hb ⟨he.1, hn⟩ he.2

/-- Membership in an induced edge set after forgetting the vertex subtype. -/
@[simp] theorem mem_image_edgeSet_induce (G : SimpleGraph V) (S : Set V) (x y : V) :
    s(x, y) ∈ Sym2.map (Subtype.val : S → V) '' (G.induce S).edgeSet ↔
      G.Adj x y ∧ x ∈ S ∧ y ∈ S := by
  constructor
  · rintro ⟨e, he, heq⟩
    induction e using Sym2.ind with
    | h a b =>
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst x
        subst y
        exact ⟨he, a.property, b.property⟩
      · subst y
        subst x
        exact ⟨he.symm, b.property, a.property⟩
  · rintro ⟨hxy, hx, hy⟩
    exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩

/-- Induced edge sets on complementary vertex sets have disjoint images. -/
theorem disjoint_image_edgeSet_induce_compl (G : SimpleGraph V) (S : Set V) :
    Disjoint (Sym2.map (Subtype.val : S → V) '' (G.induce S).edgeSet)
      (Sym2.map (Subtype.val : ↥(Sᶜ) → V) '' (G.induce Sᶜ).edgeSet) := by
  rw [Set.disjoint_left]
  intro e he hf
  induction e using Sym2.ind with
  | h x y =>
    exact ((mem_image_edgeSet_induce G Sᶜ x y).mp hf).2.1
      ((mem_image_edgeSet_induce G S x y).mp he).2.1

/-- The edge-set partition associated to a union of connected components. -/
theorem edgeSet_partition_closed (G : SimpleGraph V) (S : Set V)
    (hS : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ S ↔ y ∈ S)) :
    G.edgeSet = (Sym2.map (Subtype.val : S → V) '' (G.induce S).edgeSet) ∪
      (Sym2.map (Subtype.val : ↥(Sᶜ) → V) '' (G.induce Sᶜ).edgeSet) := by
  classical
  ext e
  induction e using Sym2.ind with
  | h x y =>
    simp only [SimpleGraph.mem_edgeSet, Set.mem_union, mem_image_edgeSet_induce,
      Set.mem_compl_iff]
    constructor
    · intro hxy
      by_cases hx : x ∈ S
      · exact Or.inl ⟨hxy, hx, (hS hxy).mp hx⟩
      · exact Or.inr ⟨hxy, hx, fun hy => hx ((hS hxy).mpr hy)⟩
    · rintro (h | h) <;> exact h.1

theorem edgeSet_ncard_partition_closed [Finite V] (G : SimpleGraph V) (S : Set V)
    (hS : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ S ↔ y ∈ S)) :
    G.edgeSet.ncard = (G.induce S).edgeSet.ncard + (G.induce Sᶜ).edgeSet.ncard := by
  rw [edgeSet_partition_closed G S hS,
    Set.ncard_union_eq (disjoint_image_edgeSet_induce_compl G S),
    sym2_ncard_image Subtype.val Subtype.val_injective,
    sym2_ncard_image Subtype.val Subtype.val_injective]

/-- Defect splits additively across any vertex set with no edges to its complement. -/
theorem defect_eq_induce_add_compl [Finite V] (G : SimpleGraph V) (b : V → Bool)
    (S : Set V) (hS : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ S ↔ y ∈ S)) :
    defect G b = defect (G.induce S) (fun x => b x.val) +
      defect (G.induce Sᶜ) (fun x => b x.val) := by
  simp only [defect, badGraph_induce]
  exact edgeSet_ncard_partition_closed (badGraph G b) S (fun _ _ h => hS h.1)

/-- An optimal assignment is optimal on every union of connected components. -/
theorem optimal_on_closed [Finite V] (G : SimpleGraph V) (b : V → Bool)
    (hb : defect G b = cost G) (S : Set V)
    (hS : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ S ↔ y ∈ S)) :
    defect (G.induce S) (fun x => b x.val) = cost (G.induce S) := by
  classical
  obtain ⟨c, hc⟩ := exists_optimal (G.induce S)
  let b' : V → Bool := fun x => if hx : x ∈ S then c ⟨x, hx⟩ else b x
  have hleft : (fun x : S => b' x.val) = c := by
    funext x
    simp [b', x.property]
  have hright : (fun x : ↥(Sᶜ) => b' x.val) = (fun x : ↥(Sᶜ) => b x.val) := by
    funext x
    exact dif_neg x.property
  have h := cost_le_defect G b'
  rw [← hb, defect_eq_induce_add_compl G b S hS,
    defect_eq_induce_add_compl G b' S hS, hleft, hright, hc] at h
  exact le_antisymm (Nat.le_of_add_le_add_right h) (cost_le_defect _ _)

/-- In particular, restricting an optimal assignment to any component is optimal. -/
theorem optimal_on_component [Finite V] {G : SimpleGraph V} {b : V → Bool}
    (hb : defect G b = cost G) (C : G.ConnectedComponent) :
    defect C.toSimpleGraph (fun x => b x.val) = cost C.toSimpleGraph :=
  optimal_on_closed G b hb C.supp (fun _ _ h => C.mem_supp_congr_adj h)

theorem cost_component_le [Finite V] (G : SimpleGraph V) (C : G.ConnectedComponent) :
    cost C.toSimpleGraph ≤ cost G :=
  induce_mono G C.supp

theorem defect_component_le [Finite V] (G : SimpleGraph V) (b : V → Bool)
    (C : G.ConnectedComponent) : defect C.toSimpleGraph (fun x => b x.val) ≤ defect G b :=
  defect_induce_le G b C.supp

/-- Every finite set of unordered pairs has at most twice as many endpoints. -/
theorem exists_edge_endpoints {E : Set (Sym2 V)} (hE : E.Finite) :
    ∃ T : Set V, T.Finite ∧ T.ncard ≤ 2 * E.ncard ∧
      ∀ e ∈ E, ∀ x ∈ e, x ∈ T := by
  classical
  let F : Finset V := hE.toFinset.biUnion Sym2.toFinset
  refine ⟨F, F.finite_toSet, ?_, ?_⟩
  · rw [Set.ncard_coe_finset, Set.ncard_eq_toFinset_card E hE]
    calc
      F.card ≤ ∑ e ∈ hE.toFinset, e.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ hE.toFinset, 2 := by
        apply Finset.sum_le_sum
        intro e _
        rw [Sym2.card_toFinset]
        split <;> omega
      _ = 2 * hE.toFinset.card := by simp [Nat.mul_comm]
  · intro e he x hx
    exact Finset.mem_biUnion.mpr ⟨e, hE.mem_toFinset.mpr he, Sym2.mem_toFinset.mpr hx⟩

theorem support_ncard_le_twice_edgeSet [Finite V] (G : SimpleGraph V) :
    G.support.ncard ≤ 2 * G.edgeSet.ncard := by
  obtain ⟨T, hT, hcard, hmem⟩ := exists_edge_endpoints (Set.toFinite G.edgeSet)
  refine (Set.ncard_le_ncard ?_ hT).trans hcard
  intro x hx
  obtain ⟨y, hxy⟩ := G.mem_support.mp hx
  exact hmem s(x, y) hxy x (by simp)

/-- The support of the bad graph is a canonical choice of the small endpoint set. -/
theorem bad_support_ncard_le [Finite V] (G : SimpleGraph V) (b : V → Bool) :
    (badGraph G b).support.ncard ≤ 2 * defect G b :=
  support_ncard_le_twice_edgeSet (badGraph G b)

/-- A small finite vertex set containing both endpoints of every monochromatic edge. -/
theorem exists_bad_endpoints [Finite V] (G : SimpleGraph V) (b : V → Bool) :
    ∃ T : Set V, T.Finite ∧ T.ncard ≤ 2 * defect G b ∧
      ∀ ⦃x y : V⦄, G.Adj x y → b x = b y → x ∈ T ∧ y ∈ T := by
  refine ⟨(badGraph G b).support, Set.toFinite _, bad_support_ncard_le G b, ?_⟩
  intro x y hxy heq
  exact ⟨⟨y, hxy, heq⟩, ⟨x, hxy.symm, heq.symm⟩⟩

/-- Removing precisely the monochromatic edges makes any binary assignment proper. -/
theorem delete_badGraph_isBipartite (G : SimpleGraph V) (b : V → Bool) :
    (G.deleteEdges (badGraph G b).edgeSet).IsBipartite := by
  apply (isBipartite_iff_exists_bool _).mpr
  refine ⟨b, ?_⟩
  intro x y h heq
  obtain ⟨hxy, hn⟩ := SimpleGraph.deleteEdges_adj.mp h
  exact hn ⟨hxy, heq⟩

/-- An optimal cut realizes the minimum by deleting an actual subset of the edges. -/
theorem exists_optimal_deletion [Finite V] (G : SimpleGraph V) :
    ∃ E : Set (Sym2 V), E.Finite ∧ E ⊆ G.edgeSet ∧ E.ncard = cost G ∧
      (G.deleteEdges E).IsBipartite := by
  obtain ⟨b, hb⟩ := exists_optimal G
  exact ⟨(badGraph G b).edgeSet, Set.toFinite _, edgeSet_mono (badGraph_le G b), hb,
    delete_badGraph_isBipartite G b⟩

/-- Cost is additive across a vertex set with no edges to its complement. -/
theorem cost_eq_induce_add_compl [Finite V] (G : SimpleGraph V) (S : Set V)
    (hS : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ S ↔ y ∈ S)) :
    cost G = cost (G.induce S) + cost (G.induce Sᶜ) := by
  obtain ⟨b, hb⟩ := exists_optimal G
  rw [← hb, defect_eq_induce_add_compl G b S hS,
    optimal_on_closed G b hb S hS,
    optimal_on_closed G b hb Sᶜ (fun _ _ h => not_congr (hS h))]

/-- Optimal edge deletion for a subgraph, keeping the edge set in the ambient type. -/
theorem subgraph_exists_optimal_deletion [Finite V] {G : SimpleGraph V} (A : G.Subgraph) :
    ∃ E : Set (Sym2 V), E.Finite ∧ E ⊆ A.edgeSet ∧ E.ncard = cost A.coe ∧
      (A.deleteEdges E).coe.IsBipartite := by
  obtain ⟨E, hE, hsub, hcard, hbip⟩ := exists_optimal_deletion A.coe
  refine ⟨Sym2.map (Subtype.val : A.verts → V) '' E, hE.image _, ?_, ?_, ?_⟩
  · rw [← A.image_coe_edgeSet_coe]
    exact Set.image_mono hsub
  · rw [sym2_ncard_image Subtype.val Subtype.val_injective, hcard]
  · rwa [← Subgraph.deleteEdges_coe_eq]

/-- Agreement with the minimum-cardinality edge-deletion definition. -/
theorem cost_eq_sInf_deleteEdges [Finite V] (G : SimpleGraph V) :
    cost G = sInf {(E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ G.edgeSet)
      (_ : (G.deleteEdges E).IsBipartite)} := by
  obtain ⟨E, _hE, hsub, hcard, hbip⟩ := exists_optimal_deletion G
  apply le_antisymm
  · refine le_csInf ⟨E.ncard, E, hsub, hbip, rfl⟩ ?_
    rintro n ⟨F, _hF, hF, rfl⟩
    exact cost_le_ncard_of_deleteEdges_bipartite G (Set.toFinite F) hF
  · exact csInf_le' ⟨E, hsub, hbip, hcard⟩

/-- The same bridge for the edge-deletion minimum on an arbitrary subgraph. -/
theorem cost_subgraph_eq_sInf_deleteEdges [Finite V] {G : SimpleGraph V} (A : G.Subgraph) :
    cost A.coe = sInf {(E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ A.edgeSet)
      (_ : (A.deleteEdges E).coe.IsBipartite)} := by
  obtain ⟨E, _hE, hsub, hcard, hbip⟩ := subgraph_exists_optimal_deletion A
  apply le_antisymm
  · refine le_csInf ⟨E.ncard, E, hsub, hbip, rfl⟩ ?_
    rintro n ⟨F, _hF, hF, rfl⟩
    exact cost_subgraph_le_ncard_of_deleteEdges_bipartite A (Set.toFinite F) hF
  · exact csInf_le' ⟨E, hsub, hbip, hcard⟩

end BipartiteProfile

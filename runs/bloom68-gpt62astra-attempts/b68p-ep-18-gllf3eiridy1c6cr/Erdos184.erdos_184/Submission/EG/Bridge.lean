import Submission.EG.Basic

/-!
# From finite edge covers on labels to decompositions of simple graphs

The labels need only embed the vertex type in `ℕ`. We lift each consecutive pair of a
labeled list to an actual edge, using injectivity to join the resulting walk segments.
Thus the subgraph of a cycle piece has *only* the vertices and edges visited by the walk.
-/

namespace EG.Bridge

universe u

open SimpleGraph

variable {V : Type*} [Fintype V]

/-- The ambient edges, with both endpoints relabeled by `ι`. -/
noncomputable def labelEdges (ι : V ↪ ℕ) (G : SimpleGraph V) : Ed :=
  open scoped Classical in G.edgeFinset.map ι.sym2Map

/-- Exact membership for an edge with endpoints in the image of the labeling. -/
theorem mem_labelEdges (ι : V ↪ ℕ) (G : SimpleGraph V) (e : Sym2 V) :
    ι.sym2Map e ∈ labelEdges ι G ↔ e ∈ G.edgeSet := by
  classical
  rw [labelEdges, Finset.mem_map', mem_edgeFinset]

private theorem lift_edge (ι : V ↪ ℕ) (G : SimpleGraph V) {x y : ℕ}
    (h : s(x,y) ∈ labelEdges ι G) :
    ∃ u v, ι u = x ∧ ι v = y ∧ G.Adj u v := by
  classical
  obtain ⟨e, he, hxy⟩ := Finset.mem_map.mp h
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : G.Adj u v := mem_edgeFinset.mp he
    rcases Sym2.eq_iff.mp hxy with h | h
    · exact ⟨u, v, h.1, h.2, huv⟩
    · exact ⟨v, u, h.2, h.1, huv.symm⟩

/-- Lift a labeled chain with specified endpoint labels. There is no need for an
inverse to `ι` on all of `ℕ`, or even for a default element of `V`. -/
private theorem walk_of_pedges (ι : V ↪ ℕ) (G : SimpleGraph V) (x y : ℕ) (l : List ℕ)
    (h : pedges (x :: l ++ [y]) ⊆ labelEdges ι G) :
    ∃ (u v : V) (p : G.Walk u v), ι u = x ∧ ι v = y ∧ p.support.map ι = x :: l ++ [y] := by
  induction l generalizing x with
  | nil =>
    obtain ⟨u, v, hu, hv, huv⟩ := lift_edge ι G (h (by simp [pedges] : s(x,y) ∈ _))
    exact ⟨u, v, huv.toWalk, hu, hv, by simp [hu, hv]⟩
  | cons z l ih =>
    obtain ⟨he, ht⟩ := Finset.insert_subset_iff.mp h
    obtain ⟨u, w, hu, hw, huw⟩ := lift_edge ι G he
    obtain ⟨w', v, p, hw', hv, hp⟩ := ih z ht
    obtain rfl : w = w' := ι.injective (hw.trans hw'.symm)
    exact ⟨u, v, p.cons huw, hu, hv, by simp [hu, hp]⟩

omit [Fintype V] in
open scoped Classical in
private theorem pedges_support (ι : V ↪ ℕ) {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    pedges (p.support.map ι) = p.edges.toFinset.map ι.sym2Map := by
  induction p with
  | nil => simp [pedges]
  | @cons u v w h p ih =>
    simp only [Walk.support_cons, List.map_cons, Walk.edges_cons, List.toFinset_cons,
      Finset.map_insert, Function.Embedding.sym2Map_apply, Sym2.map_mk, ← ih]
    rw [← p.cons_tail_support]
    rfl

omit [Fintype V] in
/-- The nodup condition omits the repeated *last* vertex; the cycle criterion for
walks omits the *first*. Rotating the singleton between the ends reconciles the two. -/
private theorem isCycle_of_support (ι : V ↪ ℕ) {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    {x : ℕ} {l : List ℕ} (h : p.support.map ι = x :: l ++ [x])
    (hn : (x :: l).Nodup) (hl : 2 ≤ l.length) : p.IsCycle := by
  have hlen : 3 ≤ p.length := by
    have heq := congrArg List.length h
    simp only [List.length_map, Walk.length_support, List.length_cons, List.length_append] at heq
    omega
  refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, hlen⟩
  apply List.Nodup.of_map ι
  rw [p.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)), List.map_tail, h]
  exact List.nodup_append_comm.mpr (show ([x] ++ l).Nodup from hn)

open scoped Classical in
private theorem regular_of_isCycle {G : SimpleGraph V} {u : V} {p : G.Walk u u} (h : p.IsCycle) :
    p.toSubgraph.coe.IsRegularOfDegree 2 := by
  intro v
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact h.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp v.property)

open scoped Classical in
private theorem realize_edge (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ∃ H : G.Subgraph, H.coe.edgeFinset.card = 1 ∧ H.edgeSet = {e} := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : G.Adj u v := he
    let H := G.subgraphOfAdj huv
    have hed : H.edgeSet = {s(u,v)} := edgeSet_subgraphOfAdj huv
    refine ⟨H, ?_, hed⟩
    calc H.coe.edgeFinset.card = H.coe.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
         _ = (Sym2.map ((↑) : H.verts → V) '' H.coe.edgeSet).ncard :=
            (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
         _ = 1 := by rw [H.image_coe_edgeSet_coe, hed, Set.ncard_singleton]

open scoped Classical in
/-- A piece inside the labeled graph lifts to a subgraph of precisely the required
kind. Its ambient edge set is the preimage of the piece along the edge embedding. -/
theorem realize_piece (ι : V ↪ ℕ) (G : SimpleGraph V) {d : Ed} (hd : Piece d)
    (hsub : d ⊆ labelEdges ι G) :
    ∃ H : G.Subgraph, ((H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      ∀ e : Sym2 V, e ∈ H.edgeSet ↔ ι.sym2Map e ∈ d := by
  rcases hd with h | ⟨x, l, hn, hl, rfl⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp (hsub (Finset.mem_singleton_self a))
    obtain ⟨H, hH, hed⟩ := realize_edge G e (mem_edgeFinset.mp he)
    refine ⟨H, Or.inr hH, fun a => ?_⟩
    rw [hed, Set.mem_singleton_iff, Finset.mem_singleton]
    exact ι.sym2Map.injective.eq_iff.symm
  · obtain ⟨u, v, p, hu, hv, hp⟩ := walk_of_pedges ι G x x l hsub
    obtain rfl : u = v := ι.injective (hu.trans hv.symm)
    have hc := isCycle_of_support ι p hp hn hl
    refine ⟨p.toSubgraph, Or.inl ⟨p.toSubgraph_connected, regular_of_isCycle hc⟩, fun e => ?_⟩
    rw [← hp, pedges_support, Finset.mem_map', List.mem_toFinset, p.mem_edges_toSubgraph]

omit [Fintype V] in
open scoped Classical in
/-- Passing from a finite indexed edge partition to a finset of subgraphs. -/
private theorem isDecomposition_image {I : Type*} [Fintype I] {G : SimpleGraph V}
    (F : I → G.Subgraph) (hd : Pairwise fun i j => Disjoint (F i).edgeSet (F j).edgeSet)
    (hu : ∀ e ∈ G.edgeSet, ∃ i, e ∈ (F i).edgeSet) :
    IsDecomposition G (Finset.univ.image F) := by
  constructor
  · intro H hH K hK hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hK
    exact hd (fun hij => hne (congrArg F hij))
  · ext e
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨H, _, he⟩
      exact H.edgeSet_subset he
    · intro he
      obtain ⟨i, hi⟩ := hu e he
      exact ⟨F i, Finset.mem_image_of_mem F (Finset.mem_univ i), hi⟩

open scoped Classical in
/-- Any cover of the labeled edges gives a decomposition of the original graph at
no increase in cost. The ambient vertex type and the embedding are arbitrary. -/
theorem decomposition_of_covers (ι : V ↪ ℕ) (G : SimpleGraph V) {k : ℕ}
    (cover : Covers (labelEdges ι G) k) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ k := by
  obtain ⟨S, hpiece, hdis, hU, hcard⟩ := cover
  have sub (d : S) : d.val ⊆ labelEdges ι G := hU ▸ Finset.subset_biUnion_of_mem id d.property
  choose F hF hmem using fun d : S => realize_piece ι G (hpiece _ d.property) (sub d)
  refine ⟨Finset.univ.image F, ?_, isDecomposition_image F ?_ ?_, ?_⟩
  · intro H hH
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    exact hF i
  · intro i j hij
    have hd : Disjoint i.val j.val := hdis i.property j.property (fun h => hij (Subtype.ext h))
    exact Set.disjoint_left.mpr fun ⦃_⦄ he₁ he₂ =>
      Finset.disjoint_left.mp hd ((hmem i _).mp he₁) ((hmem j _).mp he₂)
  · intro e he
    have he' := (mem_labelEdges ι G e).mpr he
    rw [← hU] at he'
    obtain ⟨d, hd, h⟩ := Finset.mem_biUnion.mp he'
    exact ⟨⟨d, hd⟩, (hmem ⟨d, hd⟩ _).mpr h⟩
  · calc (Finset.univ.image F).card ≤ (Finset.univ : Finset S).card := Finset.card_image_le
         _ = S.card := by simp
         _ ≤ k := hcard

/-- The labeled instance has both endpoints of every edge in the labeled vertex
set, and has no diagonal edges. -/
theorem labelEdges_on (ι : V ↪ ℕ) (G : SimpleGraph V) :
    On (Finset.univ.map ι) (labelEdges ι G) := by
  intro x y h
  obtain ⟨u, v, rfl, rfl, huv⟩ := lift_edge ι G h
  exact ⟨Finset.mem_map_of_mem ι (Finset.mem_univ u), Finset.mem_map_of_mem ι (Finset.mem_univ v),
    ι.injective.ne huv.ne⟩

open Filter

open scoped Classical in
/-- The linear-cover hypothesis on `ℕ`-labels implies the exact finite-type
Erdős–Gallai decomposition statement, with witness `f n = C * n`. -/
theorem erdos184_of_linear_covers
    (h : ∃ C : ℕ, ∀ (V : Vs) (E : Ed), On V E → Covers E (C * V.card)) :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ D : Finset G.Subgraph,
          (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
          IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨fun n => (C : ℝ) * n, (Asymptotics.isBigO_refl _ _).const_mul_left _, ?_⟩
  intro V _ _ G
  let ι : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  obtain ⟨D, hD, hdec, hcnt⟩ := decomposition_of_covers ι G (hC _ _ (labelEdges_on ι G))
  refine ⟨D, hD, hdec, ?_⟩
  simp only [Finset.card_map, Finset.card_univ] at hcnt
  change (D.card : ℝ) ≤ (C : ℝ) * (Fintype.card V : ℝ)
  exact_mod_cast hcnt

open scoped Classical in
/-- Predicate-parameterized version for a consumer whose predicate is defined on
an arbitrary finite graph rather than on `H.coe`. Normalizing cardinalities to
`ncard` makes the choice of `Fintype` instances for edges and neighbors immaterial. -/
theorem erdos184_of_linear_covers_for
    {P : {U : Type u} → [Fintype U] → SimpleGraph U → Prop}
    (h : ∃ C : ℕ, ∀ (V : Vs) (E : Ed), On V E → Covers E (C * V.card))
    (hP : ∀ {U : Type u} [Fintype U] (K : SimpleGraph U),
      (K.Connected ∧ K.IsRegularOfDegree 2) ∨ K.edgeFinset.card = 1 → P K) :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ D : Finset G.Subgraph, (∀ H ∈ D, P H.coe) ∧
          IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨f, hf, hG⟩ := erdos184_of_linear_covers.{u} h
  refine ⟨f, hf, ?_⟩
  intro V _ _ G
  obtain ⟨D, hD, hdec, hc⟩ := hG G
  refine ⟨D, fun H hH => hP H.coe ?_, hdec, hc⟩
  simpa only [IsRegularOfDegree, ← card_neighborSet_eq_degree, edgeFinset_card,
    Set.fintypeCard_eq_ncard] using hD H hH

open scoped Classical in
/-- Unconditionally, one can take one singleton-edge subgraph for each ambient edge. -/
theorem singleton_decomposition (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card = G.edgeFinset.card := by
  choose F hF hmem using fun e : G.edgeSet => realize_edge G e e.property
  refine ⟨Finset.univ.image F, ?_, isDecomposition_image F ?_ ?_, ?_⟩
  · intro H hH
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    exact hF i
  · intro i j hij
    simpa [hmem] using (Subtype.val_injective.ne hij)
  · intro e he
    exact ⟨⟨e, he⟩, by rw [hmem]; exact Set.mem_singleton e⟩
  · have hinj : Function.Injective F := by
      intro i j hij
      simpa only [hmem, Set.singleton_eq_singleton_iff, Subtype.coe_inj] using
        congrArg (fun H : G.Subgraph => H.edgeSet) hij
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, G.edgeFinset_card]

open scoped Classical in
/-- The unconditional quadratic analogue, using the singleton partition and the
bound `|E(G)| ≤ choose |V| 2`. -/
theorem erdos184_quadratic :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ D : Finset G.Subgraph,
          (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧
          IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  refine ⟨fun n => (n : ℝ) ^ 2, Asymptotics.isBigO_refl _ _, ?_⟩
  intro V _ _ G
  obtain ⟨D, hD, hdec, hcnt⟩ := singleton_decomposition G
  refine ⟨D, hD, hdec, ?_⟩
  change (D.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2
  exact_mod_cast hcnt.le.trans (G.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow _ _))

end EG.Bridge

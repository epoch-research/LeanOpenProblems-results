import Submission.Bipartite

/-!
# Transport and local gluing for cycle/edge partitions

An embedding of the vertex type sends each piece to a piece and preserves the edge
partition. In particular, adjoining isolated vertices costs nothing. This lets us
pay for a graph on its support and do induction on a residual graph on fewer vertices.
-/

open SimpleGraph

namespace Erdos184.Core

variable {U V : Type*}

/-- Change the chosen finite enumeration without changing a partition. This is useful for
subtypes with different inferred `Fintype` instances (e.g. a finset viewed as a set). -/
theorem Bound.changeFintype {d₁ d₂ : Fintype V} {G : SimpleGraph V} {b : ℕ}
    (h : @Bound V d₁ G b) : @Bound V d₂ G b := Subsingleton.elim d₁ d₂ ▸ h

variable [Fintype U] [Fintype V]

/-- The image of a single edge or a simple cycle under an embedding is again such a piece. -/
theorem Good.map {G : SimpleGraph U} {s : Finset (Sym2 U)} (h : Good G s) (f : U ↪ V) :
    Good (G.map f) (s.map f.sym2Map) := by
  classical
  rcases h with ⟨e, he, rfl⟩ | ⟨u, p, hp, rfl⟩
  · refine Or.inl ⟨f.sym2Map e, ?_, Finset.map_singleton ..⟩
    simp only [SimpleGraph.mem_edgeFinset, edgeSet_map]
    exact Set.mem_image_of_mem _ (SimpleGraph.mem_edgeFinset.mp he)
  · let φ := (SimpleGraph.Embedding.map f G).toHom
    refine Or.inr ⟨φ u, p.map φ, hp.map (f := φ) f.injective, ?_⟩
    ext e
    simp only [Walk.edges_map, List.mem_toFinset, Finset.mem_map, List.mem_map]
    rfl

/-- Push a finite edge partition forward along a vertex embedding. Vertices outside its
range are isolated in the image graph and do not require any further pieces. -/
theorem Bound.map {G : SimpleGraph U} {b : ℕ} (h : Bound G b) (f : U ↪ V) :
    Bound (G.map f) b := by
  classical
  obtain ⟨T, ht, hd, hu, hn⟩ := h
  let F (s : Finset (Sym2 U)) := s.map f.sym2Map
  refine ⟨T.image F, ?_, ?_, ?_, Finset.card_image_le.trans hn⟩
  · intro t ht'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht'
    exact (ht s hs).map f
  · intro s hs t ht' hst
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t', ht'', rfl⟩ := Finset.mem_image.mp ht'
    exact (Finset.disjoint_map _).mpr (hd _ hs' _ ht'' (fun he ↦ hst (congrArg F he)))
  · calc
      (T.image F).biUnion id = (T.biUnion id).map f.sym2Map := by
        rw [Finset.map_eq_image, Finset.biUnion_image, Finset.image_biUnion]
        simp only [F, id_eq, Finset.map_eq_image]
      _ = _ := by
        rw [hu]
        apply Finset.coe_injective
        simp only [Finset.coe_map, coe_edgeFinset, edgeSet_map]

/-- View a partition on a subtype as a partition of the same graph on the ambient type. -/
theorem Bound.spanningCoe {s : Set V} [Fintype s] {G : SimpleGraph s} {b : ℕ} (h : Bound G b) :
    Bound G.spanningCoe b := h.map (Function.Embedding.subtype _)

/-- A bound proved after restricting to any vertex set containing the support holds on `V`. -/
theorem Bound.of_induce_of_support_subset {G : SimpleGraph V} {s : Set V} [Fintype s] {b : ℕ}
    (h : Bound (G.induce s) b) (hs : G.support ⊆ s) : Bound G b := by
  simpa only [(G.spanningCoe_induce_eq_self s).mpr hs] using h.spanningCoe

/-- Glue a partition of a subgraph to a partition of its exact edge complement. -/
theorem Bound.of_sdiff {G A : SimpleGraph V} {a b : ℕ} (hA : Bound A a)
    (hR : Bound (G \ A) b) (hAG : A ≤ G) : Bound G (a + b) := by
  simpa only [sup_sdiff_cancel_right hAG] using hA.sup_of_disjoint hR disjoint_sdiff_self_right

/-- Dyadic log-linear estimate, in the finite edge-partition formulation. -/
theorem dyadic_bound (G : SimpleGraph V) :
    Bound G (((Fintype.card V).log2 + 2) * Fintype.card V) := by
  classical
  let n := Fintype.card V
  apply dyadic_aux
  calc
    G.edgeFinset.card ≤ n.choose 2 := G.card_edgeFinset_le_card_choose_two
    _ ≤ n ^ 2 := Nat.choose_le_pow ..
    _ = n * n := pow_two n
    _ ≤ _ := Nat.mul_le_mul_right n Nat.lt_log2_self.le

/-- The dyadic estimate need only pay for a vertex set containing the support. -/
theorem dyadic_bound_of_support_subset (G : SimpleGraph V) {s : Set V} (hs : G.support ⊆ s) :
    Bound G ((s.ncard.log2 + 2) * s.ncard) := by
  classical
  simpa only [Set.fintypeCard_eq_ncard] using
    (dyadic_bound (G.induce s)).of_induce_of_support_subset hs

/-- The dyadic estimate with all isolated vertices excluded from the cost. -/
theorem dyadic_bound_support (G : SimpleGraph V) :
    Bound G ((G.support.ncard.log2 + 2) * G.support.ncard) :=
  dyadic_bound_of_support_subset G subset_rfl

/-- The bipartite estimate need only pay for a vertex set containing the support. -/
theorem bipartite_bound_of_support_subset (G : SimpleGraph V) (χ : V → Bool)
    (hbip : ∀ ⦃u v⦄, G.Adj u v → χ u ≠ χ v) {s : Set V} (hs : G.support ⊆ s) :
    Bound G (2 * s.ncard) := by
  classical
  simpa only [Set.fintypeCard_eq_ncard] using
    (bipartite_bound (G.induce s) (fun x ↦ χ x)
      (fun {_ _} he ↦ hbip he)).of_induce_of_support_subset hs

/-- The bipartite estimate with all isolated vertices excluded from the cost. -/
theorem bipartite_bound_support (G : SimpleGraph V) (χ : V → Bool)
    (hbip : ∀ ⦃u v⦄, G.Adj u v → χ u ≠ χ v) : Bound G (2 * G.support.ncard) :=
  bipartite_bound_of_support_subset G χ hbip subset_rfl

/-- Edges between two disjoint sets cost at most twice the size of their union. -/
theorem between_bound (G : SimpleGraph V) {s t : Set V} (hst : Disjoint s t) :
    Bound (G.between s t) (2 * (s ∪ t).ncard) := by
  classical
  apply bipartite_bound_of_support_subset _ (fun v ↦ decide (v ∈ s)) _
    (isBipartiteWith_support_subset (between_isBipartiteWith hst))
  intro u v he
  rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simp [hu, Set.disjoint_right.mp hst hv]
  · simp [hv, Set.disjoint_right.mp hst hu]

omit [Fintype V] in
/-- Adjacency after restricting to `s` and extending back to the original vertex type. -/
theorem spanningCoe_induce_adj (G : SimpleGraph V) (s : Set V) {x y : V} :
    (G.induce s).spanningCoe.Adj x y ↔ G.Adj x y ∧ x ∈ s ∧ y ∈ s := by
  unfold SimpleGraph.spanningCoe
  rw [map_adj]
  constructor
  · rintro ⟨u, v, huv, rfl, rfl⟩
    exact ⟨huv, u.property, v.property⟩
  · rintro ⟨hxy, hx, hy⟩
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, rfl, rfl⟩

omit [Fintype V] in
/-- Compare residual and ambient degrees by embedding the neighbor sets.
This applies directly to the subgraph inequalities returned by `peel` and `peel_one`. -/
theorem degree_le_of_le_induce {s : Set V} {G : SimpleGraph V} {R : SimpleGraph s}
    (hR : R ≤ G.induce s) (x : s) [Fintype (R.neighborSet x)] [Fintype (G.neighborSet x)] :
    R.degree x ≤ G.degree (x : V) := by
  simp only [← card_neighborSet_eq_degree]
  exact Fintype.card_le_of_embedding
    ((Function.Embedding.subtype (· ∈ s)).subtypeMap fun {_} he ↦ hR he)

/-- Reinsert a covered subgraph `A` after doing recursion on the remaining vertices.
The difference is taken *before* inducing, so covered edges whose ends survive are not reused. -/
theorem Bound.glue_cover {G A : SimpleGraph V} {s : Set V} [Fintype ↥(sᶜ)] {a b : ℕ}
    (hA : Bound A a) (hAG : A ≤ G) (hcover : ∀ x ∈ s, ∀ y, G.Adj x y → A.Adj x y)
    (hR : Bound ((G \ A).induce sᶜ) b) : Bound G (b + a) := by
  have hs : (G \ A).support ⊆ sᶜ := by
    rintro x ⟨y, hxy⟩ hx
    exact hxy.2 (hcover x hx y hxy.1)
  simpa only [Nat.add_comm a b] using hA.of_sdiff (hR.of_induce_of_support_subset hs) hAG

open scoped Classical in
/-- Peel `T ⊆ H ⊆ M`: pay `a` for the graph induced by `H` and at most `2 * M.card`
for the edges between `T` and `M \ H`. No edge at `T` remains. -/
theorem peel (G : SimpleGraph V) (H T M : Finset V) (hHM : H ⊆ M) (hTH : T ⊆ H)
    (hnb : ∀ v ∈ T, ∀ w, G.Adj v w → w ∈ M) (a : ℕ) (hA : Bound (G.induce (H : Set V)) a) :
    ∃ R : SimpleGraph ↥((T : Set V)ᶜ), R ≤ G.induce ((T : Set V)ᶜ) ∧
      ∀ b : ℕ, Bound R b → Bound G (b + a + 2 * M.card) := by
  classical
  let A := (G.induce (H : Set V)).spanningCoe
  let Q : Set V := (M : Set V) \ (H : Set V)
  let B := G.between (T : Set V) Q
  have hd : Disjoint (T : Set V) Q := Set.disjoint_left.mpr fun _ hx hq ↦ hq.2 (hTH hx)
  have hlocal : (T : Set V) ∪ Q ⊆ (M : Set V) :=
    Set.union_subset (fun _ hx ↦ hHM (hTH hx)) Set.sdiff_subset
  have hB : Bound B (2 * M.card) := (between_bound G hd).mono (Nat.mul_le_mul_left _ (by
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hlocal))
  have hAB : Disjoint A B := by
    apply SimpleGraph.disjoint_left.mpr
    intro x y ha hb
    obtain ⟨_, hx, hy⟩ := (spanningCoe_induce_adj G (H : Set V)).mp ha
    rcases hb.2 with ⟨_, hq⟩ | ⟨hq, _⟩
    · exact hq.2 hy
    · exact hq.2 hx
  have hP : Bound (A ⊔ B) (a + 2 * M.card) := hA.spanningCoe.sup_of_disjoint hB hAB
  have hPG : A ⊔ B ≤ G := sup_le (G.spanningCoe_induce_le _) between_le
  have hcover : ∀ x ∈ T, ∀ y, G.Adj x y → (A ⊔ B).Adj x y := by
    intro x hx y he
    by_cases hy : y ∈ H
    · exact Or.inl ((spanningCoe_induce_adj G (H : Set V)).mpr ⟨he, hTH hx, hy⟩)
    · exact Or.inr ⟨he, Or.inl ⟨hx, hnb x hx y he, hy⟩⟩
  refine ⟨(G \ (A ⊔ B)).induce ((T : Set V)ᶜ), fun {_ _} he ↦ he.1, fun b hR ↦ ?_⟩
  simpa only [Nat.add_assoc] using hP.glue_cover hPG (s := (T : Set V)) hcover hR

/-- A cover by individual edges; the given set need only contain the actual edge set. -/
theorem bound_of_edgeSet_subset (G : SimpleGraph V) {s : Set (Sym2 V)} (hs : G.edgeSet ⊆ s) :
    Bound G s.ncard := by
  classical
  apply (trivial_bound G).mono
  rw [← Set.ncard_coe_finset, coe_edgeFinset]
  exact Set.ncard_le_ncard hs

/-- Constructing a graph from a set of edges costs at most one piece per supplied edge. -/
theorem fromEdgeSet_bound (s : Set (Sym2 V)) : Bound (fromEdgeSet s) s.ncard :=
  bound_of_edgeSet_subset _ (by rw [edgeSet_fromEdgeSet]; exact Set.sdiff_subset)

open scoped Classical in
/-- Reinsert `v` by giving each incident edge its own piece. The input can be the full graph
induced on the other vertices: no edge of that graph is incident to `v`. -/
theorem peel_one_bound (G : SimpleGraph V) (v : V) {b : ℕ}
    (hR : Bound (G.induce ({v} : Set V)ᶜ) b) : Bound G (b + G.degree v) := by
  classical
  let P := fromEdgeSet (G.incidenceSet v)
  have hc : (G.incidenceSet v).ncard = G.degree v := by
    rw [← G.coe_incidenceFinset v, Set.ncard_coe_finset, card_incidenceFinset_eq_degree]
  have hP : Bound P (G.degree v) := hc ▸ fromEdgeSet_bound (G.incidenceSet v)
  have hPG : P ≤ G := edgeSet_subset_edgeSet.mp (by
    rw [show P.edgeSet = G.incidenceSet v from G.edgeSet_fromEdgeSet_incidenceSet v]
    exact G.incidenceSet_subset v)
  have hR' : Bound ((G.deleteIncidenceSet v).induce ({v} : Set V)ᶜ) b := by
    rwa [G.induce_deleteIncidenceSet_of_notMem (by simp : v ∉ ({v} : Set V)ᶜ)]
  have hs : (G.deleteIncidenceSet v).support ⊆ ({v} : Set V)ᶜ :=
    fun _ hx ↦ (G.support_deleteIncidenceSet_subset v hx).2
  simpa only [Nat.add_comm (G.degree v) b] using hP.of_sdiff (hR'.of_induce_of_support_subset hs) hPG

open scoped Classical in
/-- Single-vertex peeling in the residual-subgraph interface of `peel`. -/
theorem peel_one (G : SimpleGraph V) (v : V) :
    ∃ R : SimpleGraph ↥(({v} : Set V)ᶜ), R ≤ G.induce (({v} : Set V)ᶜ) ∧
      ∀ b : ℕ, Bound R b → Bound G (b + G.degree v) :=
  ⟨G.induce (({v} : Set V)ᶜ), le_rfl, fun _ hR ↦ peel_one_bound G v hR⟩

end Erdos184.Core

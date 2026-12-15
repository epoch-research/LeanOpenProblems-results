import Submission.ForestSwitch583

/-!
# Adding edges to an edge partition

A decomposition of a spanning subgraph can be transferred to the full graph,
and each missing edge can be added as a one-edge path. Combining this with
`forest_exact_odd` yields a sufficient spanning-forest condition for Gallai's
bound.
-/

open SimpleGraph
open ForestSwitch583

namespace ForestPlus583

variable {V : Type*} {F G : SimpleGraph V}

/-- A single existing edge is represented by a simple one-edge walk. -/
theorem one_edge_path {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ P : PathData G, P.walk.edgeSet = {e} := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := he
    refine ⟨⟨a, b, hab.toWalk, hab.isPath_toWalk⟩, ?_⟩
    ext x
    simp

/-- Adding edges increases the path number by at most the number of added
edges. `S` may contain extra pairs that are not edges. -/
theorem add_edges_bound (hFG : F ≤ G) {D : Finset F.Subgraph}
    (hp : ∀ H ∈ D, Erdos583.IsPathSubgraph H) (hd : IsDecomposition F D)
    (S : Finset (Sym2 V))
    (hS : ∀ e, e ∈ G.edgeSet → e ∉ F.edgeSet → e ∈ S) :
    ∃ E : Finset G.Subgraph,
      (∀ H ∈ E, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G E ∧
        E.card ≤ D.card + S.card := by
  classical
  have hex (H : ↥D) : ∃ P : PathData F, H.val = P.walk.toSubgraph := by
    obtain ⟨a, b, w, hw, heq⟩ := hp H.val H.property
    exact ⟨⟨a, b, w, hw⟩, heq⟩
  choose P hP using hex
  let T : Finset (Sym2 V) := S.filter (fun e => e ∈ G.edgeSet ∧ e ∉ F.edgeSet)
  have hT (e : ↥T) : e.val ∈ G.edgeSet ∧ e.val ∉ F.edgeSet :=
    (Finset.mem_filter.mp e.property).2
  choose Q hQ using (fun e : ↥T => one_edge_path (hT e).1)
  let old (K : ↥D) : PathData G :=
    ⟨(P K).first, (P K).last, (P K).walk.mapLe hFG, (P K).simple.mapLe hFG⟩
  have oldEdges (K : ↥D) : (old K).walk.edgeSet = K.val.edgeSet := by
    change ((P K).walk.mapLe hFG).edgeSet = K.val.edgeSet
    rw [Walk.edgeSet_mapLe_eq_edgeSet, hP K, Walk.edgeSet_toSubgraph]
  have oldOld (K L : ↥D) (hKL : K ≠ L) :
      Disjoint (old K).walk.edgeSet (old L).walk.edgeSet := by
    rw [oldEdges, oldEdges]
    have hne : K.val ≠ L.val := fun heq => hKL (Subtype.ext heq)
    exact hd.1 K.property L.property hne
  have oldNew (K : ↥D) (e : ↥T) :
      Disjoint (old K).walk.edgeSet (Q e).walk.edgeSet := by
    rw [oldEdges, hQ e]
    apply Set.disjoint_left.mpr
    intro x hx hxe
    have hEq : x = e.val := hxe
    subst x
    exact (hT e).2 (K.val.edgeSet_subset hx)
  have newNew (e f : ↥T) (hef : e ≠ f) :
      Disjoint (Q e).walk.edgeSet (Q f).walk.edgeSet := by
    rw [hQ e, hQ f]
    apply Set.disjoint_left.mpr
    intro x hxe hxf
    have he : x = e.val := hxe
    have hf : x = f.val := hxf
    exact hef (Subtype.ext (he.symm.trans hf))
  let R : (↥D ⊕ ↥T) → PathData G := fun i =>
    match i with
    | .inl K => old K
    | .inr e => Q e
  have hdisj : ∀ i j, i ≠ j → Disjoint (R i).walk.edgeSet (R j).walk.edgeSet := by
    intro i j hij
    cases i with
    | inl K =>
      cases j with
      | inl L =>
        exact oldOld K L (fun h => hij (congrArg Sum.inl h))
      | inr e => exact oldNew K e
    | inr e =>
      cases j with
      | inl K => exact (oldNew K e).symm
      | inr f =>
        exact newNew e f (fun h => hij (congrArg Sum.inr h))
  have hcover : (⋃ i, (R i).walk.edgeSet) = G.edgeSet := by
    ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact (R i).walk.edges_subset_edgeSet hi
    · intro he
      by_cases heF : e ∈ F.edgeSet
      · have heD : e ∈ ⋃ H ∈ D, H.edgeSet := hd.2.symm ▸ heF
        simp only [Set.mem_iUnion] at heD
        obtain ⟨H, hH, heH⟩ := heD
        let K : ↥D := ⟨H, hH⟩
        refine ⟨Sum.inl K, ?_⟩
        change e ∈ (old K).walk.edgeSet
        rw [oldEdges]
        exact heH
      · let f : ↥T := ⟨e, Finset.mem_filter.mpr ⟨hS e he heF, he, heF⟩⟩
        refine ⟨Sum.inr f, ?_⟩
        change e ∈ (Q f).walk.edgeSet
        rw [hQ]
        rfl
  obtain ⟨E, hE, hdec, hcard⟩ := indexed_paths_to_decomposition R hdisj hcover
  refine ⟨E, hE, hdec, ?_⟩
  have hTcard : T.card ≤ S.card := Finset.card_filter_le S _
  have hidx : Fintype.card (↥D ⊕ ↥T) = D.card + T.card := by simp [Fintype.card_sum]
  rw [hidx] at hcard
  omega

/-- Restoring a finite set of deleted edges costs at most one path per edge. -/
theorem restore_deleted_edges_bound (S : Finset (Sym2 V))
    {D : Finset (G.deleteEdges (S : Set (Sym2 V))).Subgraph}
    (hp : ∀ H ∈ D, Erdos583.IsPathSubgraph H)
    (hd : IsDecomposition (G.deleteEdges (S : Set (Sym2 V))) D) :
    ∃ E : Finset G.Subgraph,
      (∀ H ∈ E, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G E ∧
        E.card ≤ D.card + S.card := by
  apply add_edges_bound (SimpleGraph.deleteEdges_le _) hp hd S
  intro e heG heF
  by_contra heS
  apply heF
  rw [SimpleGraph.edgeSet_deleteEdges]
  exact ⟨heG, heS⟩

/-- If deleting `S` leaves a forest, its odd vertices and the deleted edges
    give an explicit upper bound on the path number of the original graph. -/
theorem forest_plus_edges_bound [Fintype V] (G : SimpleGraph V)
    (S : Finset (Sym2 V)) (hF : (G.deleteEdges (S : Set (Sym2 V))).IsAcyclic) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
        2 * D.card ≤ (oddVertices (G.deleteEdges (S : Set (Sym2 V)))).card + 2 * S.card := by
  obtain ⟨E, hp, hd, he⟩ := forest_exact_odd (G.deleteEdges (S : Set (Sym2 V))) hF
  obtain ⟨D, hD, hdec, hc⟩ := restore_deleted_edges_bound S hp hd
  refine ⟨D, hD, hdec, ?_⟩
  omega

/-- The even-degree vertices of a finite graph. -/
noncomputable def evenVertices [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical
  exact (oddVertices G)ᶜ

/-- A forest and its missing edges certify Gallai's bound whenever the forest
    has enough even vertices to pay two for each deleted edge, with one extra
    unit available when the vertex count is odd. Connectedness is unnecessary. -/
theorem forest_plus_edges_satisfies_spec [Fintype V] (G : SimpleGraph V)
    (S : Finset (Sym2 V)) (hF : (G.deleteEdges (S : Set (Sym2 V))).IsAcyclic)
    (hbudget : 2 * S.card ≤
      (evenVertices (G.deleteEdges (S : Set (Sym2 V)))).card + Fintype.card V % 2) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
        D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  obtain ⟨D, hp, hd, hc⟩ := forest_plus_edges_bound G S hF
  have hsum : (oddVertices (G.deleteEdges (S : Set (Sym2 V)))).card +
      (evenVertices (G.deleteEdges (S : Set (Sym2 V)))).card = Fintype.card V := by
    exact Finset.card_add_card_compl _
  have hq := Nat.le_ceil ((Fintype.card V : ℚ) / 2)
  have hn : Fintype.card V ≤ 2 * ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
    have hq' : (Fintype.card V : ℚ) ≤
        (2 : ℚ) * (⌈(Fintype.card V : ℚ) / 2⌉₊ : ℚ) := by linarith
    exact_mod_cast hq'
  refine ⟨D, hp, hd, ?_⟩
  omega

@[simp] theorem mem_evenVertices [Fintype V] [DecidableRel G.Adj] (x : V) :
    x ∈ evenVertices G ↔ Even (G.degree x) := by
  classical
  simp only [evenVertices, Finset.mem_compl, mem_oddVertices, Nat.not_odd_iff_even]

/-- Deleting an edge decreases the degree of either endpoint by one. -/
theorem degree_delete_incident [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {a b : V} (hab : G.Adj a b) :
    (G.deleteEdges {s(a,b)}).degree a + 1 = G.degree a := by
  classical
  have hN : (G.deleteEdges {s(a,b)}).neighborFinset a = (G.neighborFinset a).erase b := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
      Finset.mem_erase, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff']
    simp [hab.ne, eq_comm, and_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hN,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_erase_add_one
  exact (SimpleGraph.mem_neighborFinset G a b).mpr hab

/-- Deleting an edge does not change the degree of a non-incident vertex. -/
theorem degree_delete_other [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {a b x : V} (hxa : x ≠ a) (hxb : x ≠ b) :
    (G.deleteEdges {s(a,b)}).degree x = G.degree x := by
  classical
  have hN : (G.deleteEdges {s(a,b)}).neighborFinset x = G.neighborFinset x := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff']
    simp [hxa, hxb]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hN,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- A graph is recovered by restoring one of its edges. -/
theorem restore_one_edge_eq {a b : V} (hab : G.Adj a b) :
    G.deleteEdges {s(a,b)} ⊔ SimpleGraph.edge a b = G := by
  classical
  apply SimpleGraph.edgeSet_injective
  rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_deleteEdges, SimpleGraph.edgeSet_edge]
  ext e
  by_cases he : e = s(a,b)
  · subst e
    simp [Sym2.mem_diagSet, hab.ne, show s(a,b) ∈ G.edgeSet from hab]
  · simp [he]

/-- When the deleted edge joins vertices already connected in the forest,
    one can exchange it with the first forest edge on their path. This yields
    a different one-edge deletion that is still a forest. -/
theorem exchange_forest_edge {a b : V} (hab : G.Adj a b)
    (hF : (G.deleteEdges {s(a,b)}).IsAcyclic)
    (hr : (G.deleteEdges {s(a,b)}).Reachable a b) :
    ∃ c : V, c ≠ a ∧ c ≠ b ∧ G.Adj a c ∧
      (G.deleteEdges {s(a,c)}).IsAcyclic := by
  classical
  let F : SimpleGraph V := G.deleteEdges {s(a,b)}
  obtain ⟨p, hp⟩ := hr.exists_isPath
  change F.Walk a b at p
  change F.IsAcyclic at hF
  cases p with
  | nil => exact (hab.ne rfl).elim
  | @cons a c b hac p =>
    have hca : c ≠ a := hac.ne.symm
    have hcb : c ≠ b := by
      intro he
      subst c
      have hno : ¬ F.Adj a b := by simp [F]
      exact hno hac
    have hfF : s(a,c) ∈ F.edgeSet := hac
    have hfe : s(a,c) ≠ s(a,b) := by
      intro he
      have hh : s(a,b) ∈ F.edgeSet := he ▸ hfF
      simp [F] at hh
    have hav : s(a,c) ∉ p.edges := (Walk.isTrail_cons hac p).mp hp.isTrail |>.2
    have hreachTail : (F.deleteEdges {s(a,c)}).Reachable c b :=
      ⟨p.toDeleteEdge s(a,c) hav⟩
    have hbridge : F.IsBridge s(a,c) :=
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hF) hac
    have hnr : ¬ (F.deleteEdges {s(a,c)}).Reachable a b := by
      intro hr'
      exact (SimpleGraph.isBridge_iff.mp hbridge) (hr'.trans hreachTail.symm)
    have hedge : (SimpleGraph.edge a b).deleteEdges {s(a,c)} = SimpleGraph.edge a b := by
      apply SimpleGraph.deleteEdges_eq_self.mpr
      apply Set.disjoint_left.mpr
      intro e he he'
      rw [SimpleGraph.edgeSet_edge] at he
      have he1 : e = s(a,b) := he.1
      have he2 : e = s(a,c) := he'
      exact hfe (he2.symm.trans he1)
    have heq : G.deleteEdges {s(a,c)} = F.deleteEdges {s(a,c)} ⊔ SimpleGraph.edge a b := by
      calc
        G.deleteEdges {s(a,c)} = (F ⊔ SimpleGraph.edge a b).deleteEdges {s(a,c)} := by
          rw [show F = G.deleteEdges {s(a,b)} from rfl, restore_one_edge_eq hab]
        _ = F.deleteEdges {s(a,c)} ⊔ (SimpleGraph.edge a b).deleteEdges {s(a,c)} := by
          rw [SimpleGraph.deleteEdges_sup]
        _ = F.deleteEdges {s(a,c)} ⊔ SimpleGraph.edge a b := by rw [hedge]
    have hF' : (F.deleteEdges {s(a,c)}).IsAcyclic := hF.anti (SimpleGraph.deleteEdges_le _)
    have hnew := hF'.sup_edge_of_not_reachable hnr
    refine ⟨c, hca, hcb, (SimpleGraph.deleteEdges_le _ : F ≤ G) hac, ?_⟩
    rw [heq]
    exact hnew

/-- A forest plus one existing edge satisfies the Gallai bound. The only
    tight case for the naive forest decomposition is an all-odd forest of
    even order; exchanging the restored edge with the first tree edge creates
    two even vertices and supplies the missing budget. -/
theorem forest_plus_one_adjacent [Fintype V] (G : SimpleGraph V) {a b : V}
    (hab : G.Adj a b) (hF : (G.deleteEdges {s(a,b)}).IsAcyclic) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
        D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  let F : SimpleGraph V := G.deleteEdges {s(a,b)}
  have hsum : (oddVertices F).card + (evenVertices F).card = Fintype.card V :=
    Finset.card_add_card_compl _
  obtain ⟨D, hp, hd, hodd⟩ := forest_exact_odd F hF
  by_cases hb : 2 ≤ (evenVertices F).card + Fintype.card V % 2
  · apply forest_plus_edges_satisfies_spec G ({s(a,b)} : Finset (Sym2 V))
    · simpa [F] using hF
    · simpa [F] using hb
  have heven0 : evenVertices F = ∅ := by
    apply Finset.card_eq_zero.mp
    omega
  have hoddAll (x : V) : Odd (F.degree x) := by
    have hx : x ∉ evenVertices F := by rw [heven0]; simp
    have hnot : ¬ Even (F.degree x) := fun h => hx ((mem_evenVertices (G := F) x).mpr h)
    exact Nat.not_even_iff_odd.mp hnot
  by_cases hG : G.IsAcyclic
  · exact forest_satisfies_spec G hG
  have hr : F.Reachable a b := by
    by_contra hnr
    have ht := hF.sup_edge_of_not_reachable hnr
    have heq : F ⊔ SimpleGraph.edge a b = G := restore_one_edge_eq hab
    rw [heq] at ht
    exact hG ht
  obtain ⟨c, hca, hcb, hac, hnew⟩ := exchange_forest_edge hab hF hr
  have hba : b ≠ a := hab.ne.symm
  have hbc : b ≠ c := hcb.symm
  have hb1 : (G.deleteEdges {s(a,b)}).degree b + 1 = G.degree b := by
    have h := degree_delete_incident (G := G) hab.symm
    rw [show s(b,a) = s(a,b) from Sym2.eq_swap] at h
    exact h
  have hb2 : (G.deleteEdges {s(a,c)}).degree b = G.degree b :=
    degree_delete_other (G := G) hba hbc
  have hbEven : Even ((G.deleteEdges {s(a,c)}).degree b) := by
    rw [hb2, ← hb1]
    exact (hoddAll b).add_one
  have hc1 : (G.deleteEdges {s(a,b)}).degree c = G.degree c :=
    degree_delete_other (G := G) hca hcb
  have hc2 : (G.deleteEdges {s(a,c)}).degree c + 1 = G.degree c := by
    have h := degree_delete_incident (G := G) hac.symm
    rw [show s(c,a) = s(a,c) from Sym2.eq_swap] at h
    exact h
  have hcEven : Even ((G.deleteEdges {s(a,c)}).degree c) := by
    have ho : Odd ((G.deleteEdges {s(a,c)}).degree c + 1) := by
      rw [hc2, ← hc1]
      exact hoddAll c
    exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp ho)
  have hbe : b ∈ evenVertices (G.deleteEdges {s(a,c)}) :=
    (mem_evenVertices (G := G.deleteEdges {s(a,c)}) b).mpr hbEven
  have hce : c ∈ evenVertices (G.deleteEdges {s(a,c)}) :=
    (mem_evenVertices (G := G.deleteEdges {s(a,c)}) c).mpr hcEven
  have heven2 : 2 ≤ (evenVertices (G.deleteEdges {s(a,c)})).card := by
    have hs : ({b,c} : Finset V) ⊆ evenVertices (G.deleteEdges {s(a,c)}) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hbe
      · exact hce
    have hcard := Finset.card_le_card hs
    simpa [hbc] using hcard
  apply forest_plus_edges_satisfies_spec G ({s(a,c)} : Finset (Sym2 V))
  · simpa using hnew
  · simpa using (Nat.le_add_right_of_le heven2)

/-- Every graph that becomes acyclic after deleting one arbitrary edge
    satisfies the exact Erdős 583 bound, even if it is disconnected. -/
theorem forest_plus_one_satisfies_spec [Fintype V] (G : SimpleGraph V) (e : Sym2 V)
    (hF : (G.deleteEdges {e}).IsAcyclic) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
        D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
    by_cases hab : G.Adj a b
    · exact forest_plus_one_adjacent G hab hF
    · have heq : G.deleteEdges {s(a,b)} = G := by
        apply SimpleGraph.deleteEdges_eq_self.mpr
        apply Set.disjoint_left.mpr
        intro e he he'
        have heeq : e = s(a,b) := he'
        subst e
        exact hab he
      rw [heq] at hF
      exact forest_satisfies_spec G hF

end ForestPlus583

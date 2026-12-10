import Submission.Basic

/-! Transport an edge partition in the finite labelled model to a decomposition of a
finite simple graph. The labels are only used for the partition: each part is realized
by a subgraph of the original graph. -/

namespace EG

open SimpleGraph Filter

namespace Bridge

variable {V : Type*}

private noncomputable def labels (V : Type*) [Fintype V] : V ↪ ℕ :=
  (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding

/-- Label both endpoints and put the smaller label first. This loses no information
about an unordered edge. -/
private def code (ι : V ↪ ℕ) : Sym2 V ↪ Edge :=
  (ι.sym2Map.trans Sym2.sortEquiv.toEmbedding).trans (Function.Embedding.subtype _)

private theorem code_pair (ι : V ↪ ℕ) (u v : V) : code ι s(u, v) = ed (ι u) (ι v) := rfl

private noncomputable def encoded [Fintype V] (G : SimpleGraph V) (ι : V ↪ ℕ) : ES :=
  open scoped Classical in G.edgeFinset.map (code ι)

private theorem mem_encoded [Fintype V] (G : SimpleGraph V) (ι : V ↪ ℕ) (e : Sym2 V) :
    code ι e ∈ encoded G ι ↔ e ∈ G.edgeSet :=
  open scoped Classical in (Finset.mem_map' _).trans mem_edgeFinset

private theorem encoded_on [Fintype V] (G : SimpleGraph V) (ι : V ↪ ℕ) :
    On (encoded G ι) (Finset.univ.map ι) := by
  classical
  intro k hk
  obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hk
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := mem_edgeFinset.mp he
    have hne := ι.injective.ne huv.ne
    rw [code_pair]
    rcases lt_or_gt_of_ne hne with h | h <;>
      simp [ed, h.le, h]

private theorem endpoints [Fintype V] (G : SimpleGraph V) (ι : V ↪ ℕ) {x y : ℕ}
    (h : ed x y ∈ encoded G ι) : (∃ u, ι u = x) ∧ ∃ v, ι v = y := by
  simpa only [Finset.mem_map, Finset.mem_univ, true_and] using ((encoded_on G ι).ed h).2

/-- The model's consecutive-pair list is the walk's edge list in the edge code. -/
private theorem code_edges (ι : V ↪ ℕ) {G : SimpleGraph V} {a b : V} (w : G.Walk a b) :
    w.edges.map (code ι) = pel (w.support.map ι) := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    rw [Walk.edges_cons, List.map_cons, Walk.support_cons, List.map_cons, ih, ← w.cons_tail_support]
    rfl

private theorem walk_edges_iff (ι : V ↪ ℕ) {G : SimpleGraph V} {a b : V} (w : G.Walk a b)
    (e : Sym2 V) : e ∈ w.toSubgraph.edgeSet ↔ code ι e ∈ pe (w.support.map ι) := by
  rw [w.mem_edges_toSubgraph, pe, List.mem_toFinset, ← code_edges,
    List.mem_map_of_injective (code ι).injective]

private theorem pe_cons_cons (x y : ℕ) (t : List ℕ) :
    pe (x :: y :: t) = insert (ed x y) (pe (y :: t)) := by
  change (ed x y :: pel (y :: t)).toFinset = _
  rw [List.toFinset_cons, pe]

/-- Lift the interior of a labelled chain, keeping its specified endpoints. -/
private theorem lift_between [Fintype V] (G : SimpleGraph V) (ι : V ↪ ℕ)
    (a b : V) (t : List ℕ) (h : pe (ι a :: (t ++ [ι b])) ⊆ encoded G ι) :
    ∃ s : List V, s.map ι = t ∧ (a :: (s ++ [b])).IsChain G.Adj := by
  induction t generalizing a with
  | nil =>
    refine ⟨[], rfl, List.isChain_pair.mpr ?_⟩
    exact (mem_encoded G ι s(a, b)).mp (h (by simp [code_pair, pe_cons_cons]))
  | cons y t ih =>
    rw [List.cons_append, pe_cons_cons, Finset.insert_subset_iff] at h
    obtain ⟨v, rfl⟩ := (endpoints G ι h.1).2
    have hav : G.Adj a v := (mem_encoded G ι s(a, v)).mp h.1
    obtain ⟨s, hs, hc⟩ := ih v h.2
    exact ⟨v :: s, by simp [hs], .cons_cons hav hc⟩

/-- A closed chain, simple before its final vertex and of length at least three,
reads as a Mathlib cycle with exactly the given support. -/
private theorem cycle_walk {G : SimpleGraph V} {a : V} {s : List V}
    (hc : (a :: (s ++ [a])).IsChain G.Adj) (hn : (a :: s).Nodup)
    (hl : 3 ≤ (a :: s).length) :
    ∃ w : G.Walk a a, w.IsCycle ∧ w.support = a :: (s ++ [a]) := by
  let l := (a :: s) ++ [a]
  have hne : l ≠ [] := by simp [l]
  let p := Walk.ofSupport l hne hc
  have hlast : l.getLast hne = a := List.getLast_concat
  let w : G.Walk a a := p.copy rfl hlast
  have hs : w.support = (a :: s) ++ [a] :=
    (p.support_copy rfl hlast).trans (Walk.support_ofSupport hne hc)
  have hlen : 3 ≤ w.length := by
    have heq := w.length_support
    rw [hs, List.length_append, List.length_singleton] at heq
    omega
  have hnn : ¬ w.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  refine ⟨w, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hlen⟩, hs⟩
  rw [Walk.isPath_def, w.support_tail_of_not_nil hnn, hs]
  exact List.nodup_append_comm.mpr hn

private abbrev Good {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open scoped Classical in (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

open scoped Classical in
private theorem cycle_good [Fintype V] {G : SimpleGraph V} {a : V}
    (w : G.Walk a a) (hw : w.IsCycle) : Good w.toSubgraph.coe := by
  refine Or.inl ⟨w.toSubgraph_connected.coe, ?_⟩
  intro v
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hw.ncard_neighborSet_toSubgraph_eq_two (w.mem_verts_toSubgraph.mp v.property)

open scoped Classical in
private theorem realize_cycle [Fintype V] (G : SimpleGraph V) (ι : V ↪ ℕ)
    {p : List ℕ} (hp : Cycle p) (h : pe p ⊆ encoded G ι) :
    ∃ H : G.Subgraph, Good H.coe ∧ ∀ e, e ∈ H.edgeSet ↔ code ι e ∈ pe p := by
  obtain ⟨x, t, rfl, hn, hl⟩ := hp
  obtain ⟨y, r, hr⟩ := List.exists_cons_of_ne_nil (show t ++ [x] ≠ [] by simp)
  have hxy : ed x y ∈ encoded G ι := h (by simp [hr, pe_cons_cons])
  obtain ⟨a, rfl⟩ := (endpoints G ι hxy).1
  obtain ⟨s, hs, hc⟩ := lift_between G ι a a t h
  have hn' : (a :: s).Nodup := List.Nodup.of_map ι (by simpa only [List.map_cons, hs] using hn)
  have hl' : 3 ≤ (a :: s).length := by simpa [← hs] using hl
  obtain ⟨w, hw, hsupp⟩ := cycle_walk hc hn' hl'
  refine ⟨w.toSubgraph, cycle_good w hw, fun e ↦ ?_⟩
  simpa only [hsupp, List.map_cons, List.map_append, List.map_nil, hs] using walk_edges_iff ι w e

private theorem coe_edge_card {G : SimpleGraph V} (H : G.Subgraph) [Fintype H.coe.edgeSet] :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard, ← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

open scoped Classical in
private theorem realize_single [Fintype V] (G : SimpleGraph V) (ι : V ↪ ℕ)
    {k : Edge} (h : k ∈ encoded G ι) :
    ∃ H : G.Subgraph, Good H.coe ∧ ∀ e, e ∈ H.edgeSet ↔ code ι e ∈ ({k} : ES) := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp h
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := mem_edgeFinset.mp he
    refine ⟨G.subgraphOfAdj hab, Or.inr ?_, fun e ↦ ?_⟩
    · rw [coe_edge_card, edgeSet_subgraphOfAdj, Set.ncard_singleton]
    · simp

open scoped Classical in
private theorem realize [Fintype V] (G : SimpleGraph V) (ι : V ↪ ℕ)
    {P : ES} (hp : Piece P) (h : P ⊆ encoded G ι) :
    ∃ H : G.Subgraph, Good H.coe ∧ ∀ e, e ∈ H.edgeSet ↔ code ι e ∈ P := by
  rcases hp with hone | ⟨p, hcyc, rfl⟩
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hone
    exact realize_single G ι (h (Finset.mem_singleton_self _))
  · exact realize_cycle G ι hcyc h

open scoped Classical in
/-- Take the image of the labelled partition under the choice of realizing subgraph.
The edge-code equivalence transports both disjointness and coverage. -/
private theorem decompose [Fintype V] (G : SimpleGraph V) (ι : V ↪ ℕ)
    {k : ℕ} (h : Cov (encoded G ι) k) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, Good H.coe) ∧ IsDecomposition G D ∧ D.card ≤ k := by
  obtain ⟨A, hp, hA, hk⟩ := h
  have rep (i : A) : ∃ H : G.Subgraph, Good H.coe ∧ ∀ e, e ∈ H.edgeSet ↔ code ι e ∈ i.val :=
    realize G ι (hA i i.property) (hp.subset i.property)
  choose H good edges using rep
  let D := A.attach.image H
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro J hJ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
    exact good i
  · intro J hJ K hK hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show J ∈ D from hJ)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (show K ∈ D from hK)
    have hij : i.val ≠ j.val := fun heq ↦ hne (congrArg H (Subtype.ext heq))
    have hd := hp.1 i.property j.property hij
    exact Set.disjoint_left.mpr fun {e} hi hj ↦
      Finset.disjoint_left.mp hd ((edges i e).mp hi) ((edges j e).mp hj)
  · ext e
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨J, _, he⟩
      exact J.edgeSet_subset he
    · intro he
      have hem : code ι e ∈ A.biUnion id := by rw [hp.2]; exact (mem_encoded G ι e).mpr he
      obtain ⟨P, hP, hep⟩ := Finset.mem_biUnion.mp hem
      let i : A := ⟨P, hP⟩
      exact ⟨H i, Finset.mem_image_of_mem H (A.mem_attach i), (edges i e).mpr hep⟩
  · calc
      D.card ≤ A.attach.card := Finset.card_image_le
      _ = A.card := Finset.card_attach
      _ ≤ k := hk

end Bridge

open scoped Classical in
/-- A uniform linear cover bound in the labelled model gives the cycle-or-edge
decomposition bound for every finite simple graph. -/
theorem bridge (h : ∃ C : ℕ, ∀ (E : ES) (S : VS), On E S → Cov E (C * S.card)) :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, (fun {U : Type _} [Fintype U] (K : SimpleGraph U) ↦
          (K.Connected ∧ K.IsRegularOfDegree 2) ∨ K.edgeFinset.card = 1) H.coe) ∧
        IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨fun n ↦ (C : ℝ) * n, Asymptotics.isBigO_const_mul_self .., ?_⟩
  intro V _ _ G
  let ι := Bridge.labels V
  obtain ⟨D, hD, hd, hk⟩ := Bridge.decompose G ι (hC _ _ (Bridge.encoded_on G ι))
  refine ⟨D, hD, hd, ?_⟩
  have hbound : D.card ≤ C * Fintype.card V := by simpa using hk
  change (D.card : ℝ) ≤ (C : ℝ) * (Fintype.card V : ℝ)
  exact_mod_cast hbound

end EG

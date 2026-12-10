import FormalConjecturesUtil

/-! # Turning a cycle packing with a small residue into an edge decomposition -/

set_option maxHeartbeats 1000000
open scoped Classical
open SimpleGraph
namespace Erdos184Aux

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

abbrev Allowed (H : G.Subgraph) : Prop :=
  H.coe.Connected ∧ H.coe.IsRegularOfDegree 2 ∨ H.coe.edgeFinset.card = 1

lemma allowed_walk {v : V} (w : G.Walk v v) (hw : w.IsCycle) : Allowed w.toSubgraph := by
  classical
  left
  refine ⟨w.toSubgraph_connected, fun i ↦ ?_⟩
  rw [Subgraph.coe_degree, Subgraph.degree, ← Nat.card_eq_fintype_card]
  change (w.toSubgraph.neighborSet i.val).ncard = 2
  exact hw.ncard_neighborSet_toSubgraph_eq_two (w.mem_verts_toSubgraph.mp i.property)

lemma edgeFinset_card_coe_eq_ncard (H : G.Subgraph) :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  classical
  rw [← H.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective)]
  simp [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']

lemma exists_single (e : G.edgeSet) : ∃ H : G.Subgraph, H.edgeSet = {e.val} ∧ Allowed H := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with | h u v =>
  change G.Adj u v at he
  refine ⟨G.subgraphOfAdj he, G.edgeSet_subgraphOfAdj he, Or.inr ?_⟩
  rw [edgeFinset_card_coe_eq_ncard, G.edgeSet_subgraphOfAdj he]
  simp

lemma decomposition_of_parts {ι : Type*} [Fintype ι] (P : ι → G.Subgraph)
    (hp : ∀ i, Allowed (P i))
    (pd : Pairwise fun i j ↦ Disjoint (P i).edgeSet (P j).edgeSet)
    (cov : ∀ e ∈ G.edgeSet, ∃ i, e ∈ (P i).edgeSet) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, Allowed H) ∧
      IsDecomposition G D ∧ D.card ≤ Fintype.card ι := by
  classical
  let D := Finset.univ.image P
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    exact hp i
  · intro H hH K hK hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hK
    exact pd (fun e ↦ hne (congrArg P e))
  · ext e
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨H, -, h⟩
      exact H.edgeSet_subset h
    · intro he
      obtain ⟨i, h⟩ := cov e he
      exact ⟨P i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, h⟩
  · exact (Finset.card_image_le).trans_eq (Finset.card_univ)

/-- Add one-edge parts for every edge missed by a packing. -/
lemma decomposition_of_pack {ι : Type*} [Fintype ι] (P : ι → G.Subgraph)
    (hp : ∀ i, Allowed (P i))
    (pd : Pairwise fun i j ↦ Disjoint (P i).edgeSet (P j).edgeSet) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, Allowed H) ∧
      IsDecomposition G D ∧ D.card ≤ Fintype.card ι + (G.edgeSet \ ⋃ i, (P i).edgeSet).ncard := by
  classical
  let R := G.edgeSet \ ⋃ i, (P i).edgeSet
  have he (e : R) : e.val ∈ G.edgeSet := e.prop.1
  choose Q hQ hQa using fun (e : R) ↦ exists_single (G := G) ⟨e.val, he e⟩
  let L : ι ⊕ R → G.Subgraph := Sum.elim P Q
  have ha (i : ι ⊕ R) : Allowed (L i) := by
    cases i <;> first | apply hp | apply hQa
  have hcross (i : ι) (e : R) : Disjoint (P i).edgeSet (Q e).edgeSet := by
    rw [hQ, Set.disjoint_singleton_right]
    exact fun h ↦ e.prop.2 (Set.mem_iUnion.mpr ⟨i,h⟩)
  have hd : Pairwise fun i j ↦ Disjoint (L i).edgeSet (L j).edgeSet := by
    intro i j hne
    cases i with
    | inl i => cases j with
               | inl j => exact pd (fun h ↦ hne (congrArg Sum.inl h))
               | inr j => exact hcross i j
    | inr i => cases j with
               | inl j => exact (hcross j i).symm
               | inr j =>
                 change Disjoint (Q i).edgeSet (Q j).edgeSet
                 simp only [hQ, Set.disjoint_singleton_right, Set.mem_singleton_iff]
                 exact fun h ↦ hne (congrArg Sum.inr (Subtype.ext h.symm))
  obtain ⟨D,hD,hdD,hcard⟩ := decomposition_of_parts L ha hd (by
    intro e heG
    by_cases h : ∃ i, e ∈ (P i).edgeSet
    · obtain ⟨i,hi⟩ := h
      exact ⟨Sum.inl i, hi⟩
    · let j : R := ⟨e, heG, fun h' ↦ h (Set.mem_iUnion.mp h')⟩
      refine ⟨Sum.inr j, ?_⟩
      change e ∈ (Q j).edgeSet
      rw [hQ]
      rfl)
  refine ⟨D,hD,hdD,hcard.trans_eq ?_⟩
  rw [Fintype.card_sum]
  exact congrArg (Fintype.card ι + ·) (by change Fintype.card R = Nat.card R; rw [Nat.card_eq_fintype_card])

/-- A walk-level interface when the main construction gives its pieces as simple closed walks. -/
lemma decomposition_of_cycles {ι : Type*} [Fintype ι] (s : ι → V)
    (W : ∀ i, G.Walk (s i) (s i)) (hp : ∀ i, (W i).IsCycle)
    (pd : Pairwise fun i j ↦ Disjoint (W i).edgeSet (W j).edgeSet) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, Allowed H) ∧
      IsDecomposition G D ∧ D.card ≤ Fintype.card ι + (G.edgeSet \ ⋃ i, (W i).edgeSet).ncard := by
  simpa only [Walk.edgeSet_toSubgraph] using
    (decomposition_of_pack (fun i ↦ (W i).toSubgraph) (fun i ↦ allowed_walk _ (hp i))
      (by simpa only [Walk.edgeSet_toSubgraph] using pd))

/-- Enlarge the ambient graph of a subgraph without changing its graph or edges. -/
def grow {G₀ : SimpleGraph V} (h : G₀ ≤ G) (F : G₀.Subgraph) : G.Subgraph :=
  {F with adj_sub := fun e ↦ h (F.adj_sub e)}

theorem grow_allowed {G₀ : SimpleGraph V} (h : G₀ ≤ G) (F : G₀.Subgraph)
    (hF : Allowed F) : Allowed (grow h F) := by
  unfold Allowed at hF ⊢
  rcases hF with ⟨hc, hr⟩ | hs
  · left
    refine ⟨hc, fun v ↦ ?_⟩
    rw [Subgraph.coe_degree, Subgraph.degree, ← Nat.card_eq_fintype_card]
    have hrv := hr.degree_eq (show F.verts from v)
    rw [Subgraph.coe_degree, Subgraph.degree, ← Nat.card_eq_fintype_card] at hrv
    exact hrv
  · right
    rw [edgeFinset_card_coe_eq_ncard] at hs ⊢
    exact hs

lemma acyclic_edge_bound (F : SimpleGraph V) (hF : F.IsAcyclic) :
    F.edgeFinset.card ≤ Fintype.card V := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h => simp [SimpleGraph.edgeFinset]
  | inr h =>
    obtain ⟨T,hT,-,hTree⟩ :=
      (connected_top : (⊤ : SimpleGraph V).Connected).exists_isTree_le_of_le_of_isAcyclic le_top hF
    exact (Finset.card_mono (edgeFinset_mono hT)).trans (by have := hTree.card_edgeFinset; omega)

lemma degree_disj_sup {F H : SimpleGraph V} (h : Disjoint F H) (v : V) :
    (F ⊔ H).degree v = F.degree v + H.degree v := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_sup_of_disjoint _ h,
    Finset.card_disjUnion, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]

lemma degree_ncard {W : Type*} (X : SimpleGraph W) (w : W) [Fintype (X.neighborSet w)] :
    X.degree w = (X.neighborSet w).ncard := by
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  rfl

lemma even_cycle_degrees {v : V} (w : G.Walk v v) (hw : w.IsCycle) (x : V) :
    Even (w.toSubgraph.spanningCoe.degree x) := by
  classical
  rw [Subgraph.degree_spanningCoe]
  by_cases hx : x ∈ w.toSubgraph.verts
  · rw [Subgraph.degree, ← Nat.card_eq_fintype_card]
    change Even (w.toSubgraph.neighborSet x).ncard
    rw [hw.ncard_neighborSet_toSubgraph_eq_two (w.mem_verts_toSubgraph.mp hx)]
    decide
  · rw [Subgraph.degree_of_notMem_verts hx]
    exact Even.zero

/-- Delete at most `|V|` edges to obtain a spanning even graph. -/
lemma even_core (G : SimpleGraph V) :
    ∃ H ≤ G, (∀ v, Even (H.degree v)) ∧ (G \ H).edgeFinset.card ≤ Fintype.card V := by
  classical
  let S := Finset.univ.filter (fun H : SimpleGraph V ↦ H ≤ G ∧ ∀ v, Even (H.neighborSet v).ncard)
  have hbot : (⊥ : SimpleGraph V) ∈ S := by simp [S]
  obtain ⟨H,hH,hmax⟩ := S.exists_max_image (fun F ↦ F.edgeSet.ncard) ⟨⊥,hbot⟩
  obtain ⟨hle,hev⟩ := (Finset.mem_filter.mp hH).2
  refine ⟨H,hle,fun v ↦ by rw [degree_ncard]; exact hev v,?_⟩
  suffices hy : (G \ H).IsAcyclic by
    convert! acyclic_edge_bound _ hy using 2
    ext e
    simp
  intro v w hw
  let C := w.toSubgraph.spanningCoe
  have hleC : C ≤ G \ H := w.toSubgraph.spanningCoe_le
  have hdHC : Disjoint H C := disjoint_sdiff_self_right.mono_right hleC
  have hevC (u) : Even (C.degree u) := even_cycle_degrees w hw u
  have hH' : H ⊔ C ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, sup_le hle (hleC.trans sdiff_le), ?_⟩
    intro u
    have hh := (hev u).add (hevC u)
    have hdeg := degree_disj_sup hdHC u
    simp only [degree_ncard] at hdeg hh
    exact hdeg.symm ▸ hh
  have hnot : C ≠ ⊥ := by
    intro h
    have h2 := hw.ncard_neighborSet_toSubgraph_eq_two w.start_mem_support
    have : w.toSubgraph.neighborSet v = ∅ := by
      change C.neighborSet v = ∅
      simp [h]
    simp [this] at h2
  have hlt : H < H ⊔ C := lt_of_le_of_ne le_sup_left (by
    intro e
    have : C ≤ H := e ▸ le_sup_right
    exact hnot (hdHC.eq_bot_of_ge this))
  exact (Set.ncard_lt_ncard (edgeSet_strict_mono hlt)).not_ge (hmax _ hH')

/-- Pass a linear bound for decompositions of even graphs to all finite graphs. -/
lemma decomposition_via_even (G : SimpleGraph V) (K : ℕ)
    (hver : ∀ H : SimpleGraph V, (∀ v, Even (H.degree v)) →
      ∃ D : Finset H.Subgraph, (∀ P ∈ D, Allowed P) ∧ IsDecomposition H D ∧
        D.card ≤ K * Fintype.card V) :
    ∃ D : Finset G.Subgraph, (∀ P ∈ D, Allowed P) ∧ IsDecomposition G D ∧
        D.card ≤ (K+1) * Fintype.card V := by
  classical
  obtain ⟨H,hle,hev,hcard⟩ := even_core G
  obtain ⟨D,hD,hdj,hsize⟩ := hver H hev
  let L : D → G.Subgraph := fun i ↦ grow hle i.val
  have hdje : Pairwise fun i j ↦ Disjoint (L i).edgeSet (L j).edgeSet := by
    intro i j hij
    exact hdj.1 i.prop j.prop (fun h ↦ hij (Subtype.ext h))
  obtain ⟨D',ha,hd',hs⟩ := decomposition_of_pack L (fun i ↦ grow_allowed hle i.val (hD _ i.prop)) hdje
  refine ⟨D',ha,hd',hs.trans ?_⟩
  have hUnion : ⋃ i, (L i).edgeSet = H.edgeSet := by
    rw [← hdj.2]
    ext e
    simp only [Set.mem_iUnion, exists_prop, Subtype.exists]
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨i,hi,he⟩
    · rintro ⟨i,hi,he⟩
      exact ⟨i,hi,he⟩
  rw [hUnion, ← edgeSet_sdiff, Fintype.card_coe]
  have hr : (G \ H).edgeSet.ncard ≤ Fintype.card V := by
    convert hcard using 1
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
    rfl
  rw [add_mul, one_mul]
  exact Nat.add_le_add hsize hr

end Erdos184Aux

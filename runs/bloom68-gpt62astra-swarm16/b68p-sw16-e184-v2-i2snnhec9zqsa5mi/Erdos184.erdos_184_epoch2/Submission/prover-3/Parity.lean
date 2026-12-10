import FormalConjecturesUtil

/-! # Forest parity correction for cycle decompositions. -/

set_option maxHeartbeats 1200000

universe u

open SimpleGraph Filter
open scoped Classical
namespace EGCyclePacking

variable {V : Type*} [Fintype V]

/-- An edge or a cycle on the vertices of a subgraph. -/
def CE {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

abbrev Good {G : SimpleGraph V} (K : G.Subgraph) : Prop := CE K.coe

/-- A subgraph inclusion that preserves vertex sets and `coe` definitionally. -/
def liftSub {H G : SimpleGraph V} (h : H ≤ G) (K : H.Subgraph) : G.Subgraph where
  verts := K.verts
  Adj := K.Adj
  adj_sub h' := h <| K.adj_sub h'
  edge_vert := K.edge_vert
  symm := K.symm

omit [Fintype V] in
/-- Phrasing the predicates on ambient edge sets rather than dependent edges. -/
lemma card_edges_eq {G : SimpleGraph V} (K : G.Subgraph) [Fintype K.coe.edgeSet] :
    K.coe.edgeFinset.card = K.edgeSet.ncard := by
  rw [← K.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.coe_injective)]
  exact (Set.ncard_eq_toFinset_card' _).symm

omit [Fintype V] in
lemma two_on_cycle {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle)
    {x : V} [Fintype (p.toSubgraph.neighborSet x)] (hx : x ∈ p.toSubgraph.verts) : p.toSubgraph.degree x = 2 := by
  rw [← Subgraph.finset_card_neighborSet_eq_degree, ← Set.ncard_eq_toFinset_card']
  exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp hx)

lemma cycle_good {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    Good p.toSubgraph := by
  refine Or.inl ⟨p.toSubgraph_connected.coe, fun x ↦ ?_⟩
  rw [Subgraph.coe_degree]
  exact two_on_cycle hp x.property

lemma acyclic_edge_bound {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.IsAcyclic) :
    G.edgeFinset.card ≤ Fintype.card V := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    simpa using G.card_edgeFinset_le_card_choose_two
  | inr h =>
    obtain ⟨T, hGT, _, hT⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic le_top hG
    have hle := Finset.card_mono (SimpleGraph.edgeFinset_mono hGT)
    have := hT.card_edgeFinset
    omega

/-- One can obtain a subgraph with only even degrees by deleting at most `n` edges. -/
lemma exists_even_part (G : SimpleGraph V) : ∃ H ≤ G, (∀ x, Even (H.degree x)) ∧
    (G \ H).edgeFinset.card ≤ Fintype.card V := by
  classical
  let S : Set (SimpleGraph V) := {K | K ≤ G ∧ ∀ x, Even (K.degree x)}
  have hSne : S.Nonempty := ⟨⊥, bot_le, by simp [degree]⟩
  obtain ⟨H, hH, hmax⟩ := S.toFinite.exists_maximal hSne
  rcases hH with ⟨hHle, hHeven⟩
  refine ⟨H, hHle, hHeven, acyclic_edge_bound (G := G \ H) <| fun v p hp ↦ ?_⟩
  let K := p.toSubgraph.spanningCoe
  have hKle : K ≤ G \ H := p.toSubgraph.spanningCoe_le
  have hdisj : Disjoint H K := disjoint_sdiff_self_right.mono_right hKle
  have hKeven (x : V) : Even (K.degree x) := by
    rw [Subgraph.degree_spanningCoe]
    by_cases hx : x ∈ p.toSubgraph.verts
    · rw [two_on_cycle hp hx]; decide
    · rw [Subgraph.degree_of_notMem_verts hx]; simp
  have hmem : H ⊔ K ∈ S := by
    refine ⟨sup_le hHle (hKle.trans sdiff_le), fun x ↦ ?_⟩
    have hadd := congrArg Finset.card (neighborFinset_sup_of_disjoint x hdisj)
    rw [Finset.card_disjUnion] at hadd
    have h : Even (H.degree x + K.degree x) := (hHeven x).add (hKeven x)
    convert! h using 1
    convert! hadd using 2
    congr 2
    apply Subsingleton.elim
  have hKH : K ≤ H := le_sup_right.trans (hmax hmem le_sup_left)
  have hKbot : K = ⊥ := le_antisymm (le_trans (le_inf hKH le_rfl) hdisj.le_bot) bot_le
  have hadj : K.Adj v p.snd := p.toSubgraph_adj_snd hp.not_nil
  simp [hKbot] at hadj

/-- Edge decomposition using only individual edges. -/
lemma exists_edge_decomp (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ D : Finset G.Subgraph, (∀ K ∈ D, Good K) ∧ IsDecomposition G D ∧
      D.card ≤ G.edgeFinset.card := by
  classical
  choose K hK using show ∀ e : G.edgeSet, ∃ K : G.Subgraph, K.edgeSet = {e.1} by
    rintro ⟨e, he⟩; cases e using Sym2.ind with | _ a b =>
      exact ⟨G.subgraphOfAdj (G.mem_edgeSet.mp he), edgeSet_subgraphOfAdj _⟩
  let D := Finset.univ.image K
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro L hL
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hL
    right; rw [card_edges_eq, hK, Set.ncard_singleton]
  · intro L hL M hM hne
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hM
    change Disjoint (K e).edgeSet (K f).edgeSet
    rw [hK, hK]
    exact Set.disjoint_singleton.mpr (fun hef ↦ hne (congrArg K <| Subtype.ext hef))
  · ext e
    constructor
    · simp only [Set.mem_iUnion, exists_prop]; rintro ⟨L, hL, he⟩; exact L.edgeSet_subset he
    · intro he
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨K ⟨e, he⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [hK]⟩
  · simpa [D, edgeFinset_card] using (Finset.card_image_le (s := Finset.univ) (f := K))

omit [Fintype V] in
@[simp] lemma edgeSet_lift {G H : SimpleGraph V} (h : H ≤ G) (K : H.Subgraph) :
    (liftSub h K).edgeSet = K.edgeSet := rfl

omit [Fintype V] in
lemma lifted_partition {H G : SimpleGraph V} {D : Finset H.Subgraph} (h : H ≤ G)
    (hD : IsDecomposition H D) :
    (D.image (liftSub h) : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
      (⋃ K ∈ D.image (liftSub h), K.edgeSet) = H.edgeSet := by
  classical
  constructor
  · intro L hL M hM hne
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hM
    exact hD.1 hA hB (fun e ↦ hne (congrArg _ e))
  · rw [← hD.2]
    ext e
    simp [Finset.mem_image]

/-- A numerical bound for the size of an exact cycle-and-edge decomposition. -/
def Bounded (G : SimpleGraph V) (b : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ K ∈ D, Good K) ∧ IsDecomposition G D ∧ D.card ≤ b

lemma Bounded.mono {G : SimpleGraph V} {a b : ℕ} (h : Bounded G a) (hab : a ≤ b) :
    Bounded G b := by
  obtain ⟨D, hD, hD', hcard⟩ := h
  exact ⟨D, hD, hD', hcard.trans hab⟩

lemma Bounded.sup {G H : SimpleGraph V} (hdisj : Disjoint G H) {a b : ℕ}
    (hG : Bounded G a) (hH : Bounded H b) : Bounded (G ⊔ H) (a + b) := by
  classical
  obtain ⟨D, Dgood, hD, hDc⟩ := hG
  obtain ⟨E, Egood, hE, hEc⟩ := hH
  let D' := D.image (liftSub (show G ≤ G ⊔ H from le_sup_left))
  let E' := E.image (liftSub (show H ≤ G ⊔ H from le_sup_right))
  obtain ⟨Ddisj, Dun⟩ := lifted_partition (G := G ⊔ H) le_sup_left hD
  obtain ⟨Edisj, Eun⟩ := lifted_partition (G := G ⊔ H) le_sup_right hE
  change (⋃ K ∈ D', K.edgeSet) = G.edgeSet at Dun
  change (⋃ K ∈ E', K.edgeSet) = H.edgeSet at Eun
  refine ⟨D' ∪ E', ?_, ⟨?_, ?_⟩, ?_⟩
  · intro K h
    obtain h | h := Finset.mem_union.mp h
    · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h
      change @CE K.verts _ K.coe
      have ht := Dgood K hK
      unfold Good at ht
      convert! ht using 1
    · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h
      change @CE K.verts _ K.coe
      have ht := Egood K hK
      unfold Good at ht
      convert! ht using 1
  · rw [Finset.coe_union]
    apply Ddisj.union Edisj
    intro L hL M hM _
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hM
    exact (disjoint_edgeSet.mpr hdisj).mono A.edgeSet_subset B.edgeSet_subset
  · rw [SimpleGraph.edgeSet_sup, ← Dun, ← Eun]
    ext e
    simp only [Set.mem_iUnion, exists_prop, Set.mem_union, Finset.mem_union]
    grind
  · exact (Finset.card_union_le _ _).trans (add_le_add
      (Finset.card_image_le.trans hDc) (Finset.card_image_le.trans hEc))

/-- It suffices (up to one unit of constant) to obtain the conjectured bound
for graphs with even degrees. -/
lemma of_bounded_even {c : ℕ} (even_case : ∀ (H : SimpleGraph V),
    (∀ x, Even (H.degree x)) → Bounded H (c * Fintype.card V)) (G : SimpleGraph V) :
    Bounded G ((c+1) * Fintype.card V) := by
  obtain ⟨H, hHle, hH, hR⟩ := exists_even_part G
  have h := (even_case H hH).sup (H := G \ H) disjoint_sdiff_self_right
    ((show Bounded (G \ H) (G \ H).edgeFinset.card from exists_edge_decomp (G \ H)).mono hR)
  rwa [sup_sdiff_self, sup_of_le_right hHle, ← Nat.succ_mul] at h

/-- From a uniform bound for even graphs obtain the full Erdős–Gallai bound. -/
theorem erdos184_of_even (c : ℕ) (h : ∀ {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W), (∀ x, Even (H.degree x)) → Bounded H (c * Fintype.card W)) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W),
      ∃ D : Finset G.Subgraph, (∀ K ∈ D, CE K.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card W) := by
  refine ⟨fun n ↦ ((c+1 : ℕ) : ℝ) * (n : ℝ),
    (Asymptotics.isBigO_refl _ _).const_mul_left _, ?_⟩
  intro W _ _ G
  obtain ⟨D, Dgood, hD, hDc⟩ := of_bounded_even (V := W) (fun H he ↦ h H he) G
  exact ⟨D, Dgood, hD, by dsimp; exact_mod_cast hDc⟩

end EGCyclePacking
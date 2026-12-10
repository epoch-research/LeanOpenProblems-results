import Submission.Glue

/-!
# Minimum cost of a cycle-and-edge decomposition

`cost_le` characterizes the minimum without mentioning minimization. Costs add as upper bounds
for disjoint edge partitions. Embedding a graph into a larger vertex type (adding isolated
vertices) does not increase its cost; in particular bounds may use just a support set.
Given a uniform linear bound on bipartite graphs, binary color splitting gives a logarithmic
bound on all graphs and a three-layer linear bound on six-colorable graphs.
-/

open SimpleGraph

namespace Erdos184

universe u v

section Minimum

variable {V : Type u} [Fintype V] {G A B : SimpleGraph V}

private theorem exists_size (G : SimpleGraph V) :
    ∃ k : ℕ, ∃ D : Finset G.Subgraph, (∀ J ∈ D, Atomic J) ∧ IsDecomposition G D ∧ D.card = k := by
  classical
  obtain ⟨D, hJ, hd, -⟩ := singletons G
  exact ⟨D.card, D, fun J h ↦ (atomic_iff J).mpr (.inr (hJ J h)), hd, rfl⟩

/-- The least number of pieces in an edge decomposition of `G` into cycles and single edges. -/
noncomputable def cost (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_size G)

/-- An optimal finite decomposition exists (including for an empty vertex type). -/
theorem exists_decomposition_cost (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph, (∀ J ∈ D, Atomic J) ∧ IsDecomposition G D ∧ D.card = cost G := by
  classical
  exact Nat.find_spec (exists_size G)

theorem cost_le_card {D : Finset G.Subgraph} (ha : ∀ J ∈ D, Atomic J)
    (hd : IsDecomposition G D) : cost G ≤ D.card := by
  classical
  exact Nat.find_min' (exists_size G) ⟨D, ha, hd, rfl⟩

theorem cost_le {k : ℕ} : cost G ≤ k ↔
    ∃ D : Finset G.Subgraph, (∀ J ∈ D, Atomic J) ∧ IsDecomposition G D ∧ D.card ≤ k := by
  constructor
  · intro h
    obtain ⟨D, ha, hd, hc⟩ := exists_decomposition_cost G
    exact ⟨D, ha, hd, hc.trans_le h⟩
  · rintro ⟨D, ha, hd, hc⟩
    exact (cost_le_card ha hd).trans hc

/-- Singleton decomposition, in a form independent of the chosen edge-set `Fintype`. -/
theorem cost_le_edgeSet_ncard (G : SimpleGraph V) : cost G ≤ G.edgeSet.ncard := by
  classical
  obtain ⟨D, hJ, hd, hc⟩ := singletons G
  exact (cost_le_card (fun J h ↦ (atomic_iff J).mpr (.inr (hJ J h))) hd).trans
    (hc.trans (ecard_eq_ncard G)).le

theorem cost_le_edgeCard (G : SimpleGraph V) [Fintype G.edgeSet] : cost G ≤ G.edgeFinset.card := by
  rw [ecard_eq_ncard]
  exact cost_le_edgeSet_ncard G

@[simp] theorem cost_bot : cost (⊥ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using cost_le_edgeSet_ncard (⊥ : SimpleGraph V))

@[simp] theorem cost_eq_zero_iff : cost G = 0 ↔ G = ⊥ := by
  constructor
  · intro h
    obtain ⟨D, -, hd, hc⟩ := exists_decomposition_cost G
    obtain rfl : D = ∅ := Finset.card_eq_zero.mp (hc.trans h)
    exact edgeSet_eq_empty.mp (by simpa using hd.2.symm)
  · rintro rfl
    exact cost_bot

/-- Two edge-disjoint spanning graphs may be decomposed separately. -/
theorem cost_sup_le_of_disjoint (hd : Disjoint A B) : cost (A ⊔ B) ≤ cost A + cost B := by
  obtain ⟨s, hsa, hsd, hsc⟩ := exists_decomposition_cost A
  obtain ⟨t, hta, htd, htc⟩ := exists_decomposition_cost B
  apply cost_le.mpr
  exact ⟨unionDec le_sup_left le_sup_right s t, unionDec_atomic _ _ hsa hta,
    unionDec_ok _ _ hd rfl hsd htd, (unionDec_card ..).trans (by rw [hsc, htc])⟩

/-- In particular, charge for a spanning subgraph and recurse on the residual edges. -/
theorem cost_le_add_sdiff (h : A ≤ G) : cost G ≤ cost A + cost (G \ A) := by
  calc
    cost G = cost (A ⊔ G \ A) := congrArg cost (sup_sdiff_cancel_right h).symm
    _ ≤ _ := cost_sup_le_of_disjoint disjoint_sdiff_self_right

/-- Subadditivity for a finite edge partition on one ambient vertex type. -/
theorem cost_finsetSup_le {ι : Type*} (s : Finset ι) (F : ι → SimpleGraph V)
    (hd : (s : Set ι).PairwiseDisjoint F) : cost (s.sup F) ≤ ∑ i ∈ s, cost (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hd' : (s : Set ι).PairwiseDisjoint F := fun _ hi _ hj hij ↦
      hd (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
    have had : Disjoint (F a) (s.sup F) := Finset.disjoint_sup_right.mpr fun _ hi ↦
      hd (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (cost_sup_le_of_disjoint had).trans (Nat.add_le_add_left (ih hd') _)

end Minimum

section Transport

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Atomicity depends only on the intrinsic graph of a piece. -/
theorem atomic_of_coe_iso {J : G.Subgraph} {K : H.Subgraph} (e : J.coe ≃g K.coe)
    (ha : Atomic J) : Atomic K := by
  rcases ha with ⟨hconn, hdeg⟩ | he
  · refine .inl ⟨e.connected_iff.mp hconn, fun w ↦ ?_⟩
    obtain ⟨v, rfl⟩ := e.surjective w
    exact (Set.ncard_congr' (e.mapNeighborSet v)).symm.trans (hdeg v)
  · exact .inr ((Set.ncard_congr' e.mapEdgeSet).symm.trans he)

/-- Mapping a piece by any injective graph homomorphism preserves its shape. -/
@[simp] theorem atomic_map_copy (f : Copy G H) (J : G.Subgraph) :
    Atomic (J.map f.toHom) ↔ Atomic J :=
  ⟨atomic_of_coe_iso (f.isoSubgraphMap J).symm, atomic_of_coe_iso (f.isoSubgraphMap J)⟩

open scoped Classical in
/-- The embedded image of an edge decomposition is an edge decomposition of the image graph. -/
theorem decomposition_map (f : V ↪ W) {D : Finset G.Subgraph} (hd : IsDecomposition G D) :
    IsDecomposition (G.map f) (D.image (Subgraph.map (Embedding.map f G).toHom)) := by
  classical
  let j := (Embedding.map f G).toHom
  constructor
  · intro K hK L hL hne
    obtain ⟨K, hk, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨L, hl, rfl⟩ := Finset.mem_image.mp hL
    have hdis := hd.1 hk hl (fun h ↦ hne (congrArg (Subgraph.map j) h))
    change Disjoint (K.map j).edgeSet (L.map j).edgeSet
    simp only [Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective f.sym2Map.injective hdis
  · rw [Finset.set_biUnion_finset_image, edgeSet_map, ← hd.2, Set.image_iUnion₂]
    simp only [Subgraph.edgeSet_map]
    rfl

variable [Fintype V] [Fintype W]

/-- Extending an embedding by isolated vertices costs no extra pieces. -/
theorem cost_map_le (f : V ↪ W) (G : SimpleGraph V) : cost (G.map f) ≤ cost G := by
  classical
  obtain ⟨D, ha, hd, hc⟩ := exists_decomposition_cost G
  refine cost_le.mpr ⟨_, ?_, decomposition_map f hd, Finset.card_image_le.trans hc.le⟩
  intro J hJ
  obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hJ
  exact (atomic_map_copy (Embedding.map f G).toCopy K).mpr (ha K hK)

/-- Bound the cost on any subtype containing all nonisolated vertices. -/
theorem cost_le_induce (G : SimpleGraph V) (s : Set V) [Fintype s] (hs : G.support ⊆ s) :
    cost G ≤ cost (G.induce s) := by
  calc
    cost G = cost (G.induce s).spanningCoe := congrArg cost ((G.spanningCoe_induce_eq_self s).mpr hs).symm
    _ ≤ _ := cost_map_le (.subtype _) _

/-- Finset-supported version; the induced graph has precisely `s.card` ambient vertices. -/
theorem cost_le_induce_of_support_subset (G : SimpleGraph V) (s : Finset V)
    (hs : G.support ⊆ (s : Set V)) : cost G ≤ cost (G.induce (s : Set V)) :=
  cost_le_induce G _ hs

end Transport

section Cycle

variable {V : Type u} {G : SimpleGraph V}

/-- A simple closed walk gives an atomic piece on exactly its own vertices. -/
theorem atomic_toSubgraph_of_isCycle {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    Atomic p.toSubgraph :=
  .inl ⟨p.toSubgraph_connected.coe, fun w ↦
    (Set.ncard_congr' (Subgraph.coeNeighborSetEquiv w)).trans
      (hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp w.property))⟩

variable [Fintype V]

/-- The one-piece bound is valid even when extending an atomic piece by ambient isolates. -/
theorem cost_spanningCoe_le_one_of_atomic {J : G.Subgraph} (hJ : Atomic J) :
    cost J.spanningCoe ≤ 1 := by
  classical
  rw [← J.spanningCoe_coe]
  apply (cost_map_le (.subtype _) J.coe).trans
  refine cost_le.mpr ⟨{⊤}, ?_, ?_, by simp⟩
  · simpa only [Finset.mem_singleton, forall_eq] using
      (atomic_of_coe_iso (K := (⊤ : J.coe.Subgraph)) Subgraph.topIso.symm hJ)
  · simp [IsDecomposition]

/-- Remove the edges of one simple cycle, preserving its cost as a single piece. -/
theorem cost_le_one_add_sdiff_cycle {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    cost G ≤ 1 + cost (G \ p.toSubgraph.spanningCoe) :=
  (cost_le_add_sdiff p.toSubgraph.spanningCoe_le).trans
    (Nat.add_le_add_right (cost_spanningCoe_le_one_of_atomic (atomic_toSubgraph_of_isCycle hp)) _)

end Cycle

section BinaryColoring

/-- A uniform linear cost bound for all finite bipartite graphs in a fixed universe. -/
def BipartiteBound.{w} (b : ℕ) : Prop :=
  ∀ {W : Type w} [Fintype W] (H : SimpleGraph W), H.IsBipartite → cost H ≤ b * Fintype.card W

variable {V : Type u} {G : SimpleGraph V}

/-- Peel off edges whose endpoint colors have different low bits. On the remaining edges
integer division of both colors by two still gives a proper coloring. -/
theorem exists_bipartite_sdiff_colorable {k : ℕ} (hc : G.Colorable (2 * k)) :
    ∃ A ≤ G, A.IsBipartite ∧ (G \ A).Colorable k := by
  obtain ⟨c, hlt⟩ := (colorable_iff_exists_bdd_nat_coloring _).mp hc
  let A := G ⊓ (completeGraph ℕ).comap (fun v ↦ c v % 2)
  refine ⟨A, inf_le_left, ?_, ?_⟩
  · apply (colorable_iff_exists_bdd_nat_coloring 2).mpr
    exact ⟨Coloring.mk (fun v ↦ c v % 2) (fun h ↦ h.2), fun v ↦ Nat.mod_lt _ (by decide)⟩
  · apply (colorable_iff_exists_bdd_nat_coloring k).mpr
    refine ⟨Coloring.mk (fun v ↦ c v / 2) ?_, fun v ↦ ?_⟩
    · intro v w hvw
      obtain ⟨h, hnot⟩ := (sdiff_adj ..).mp hvw
      have he : c v % 2 = c w % 2 := by
        by_contra hn
        exact hnot ⟨h, hn⟩
      have hne := c.valid h
      omega
    · change c v / 2 < k
      have := hlt v
      omega

variable [Fintype V] {b : ℕ}

/-- With `t` bits in a proper coloring, it takes at most `t` bipartite layers to partition
all the edges. No hypothesis on the number or sizes of the color classes is needed. -/
theorem cost_le_of_colorable_pow_two (hb : BipartiteBound.{u} b) {t : ℕ}
    (hc : G.Colorable (2 ^ t)) : cost G ≤ b * Fintype.card V * t := by
  induction t generalizing G with
  | zero =>
    have h : G = ⊥ := colorable_one_iff.mp (by simpa only [pow_zero] using hc)
    simp [h]
  | succ t ih =>
    obtain ⟨A, hA, hBip, hr⟩ := exists_bipartite_sdiff_colorable (G := G) (k := 2 ^ t)
      (by simpa only [pow_succ, Nat.mul_comm (2 ^ t) 2] using hc)
    calc
      cost G ≤ cost A + cost (G \ A) := cost_le_add_sdiff hA
      _ ≤ b * Fintype.card V + b * Fintype.card V * t := Nat.add_le_add (hb A hBip) (ih hr)
      _ = b * Fintype.card V * (t + 1) := by rw [Nat.mul_succ, Nat.add_comm]

/-- The ceiling logarithm of the number of colors suffices, with no exceptional cases. -/
theorem cost_le_clog_of_colorable (hb : BipartiteBound.{u} b) {k : ℕ} (hc : G.Colorable k) :
    cost G ≤ b * Fintype.card V * Nat.clog 2 k :=
  cost_le_of_colorable_pow_two hb (hc.mono (Nat.le_pow_clog (by decide) k))

/-- Color vertices by their own IDs. This also works for empty or singleton vertex types. -/
theorem cost_le_log_of_bipartiteBound (hb : BipartiteBound.{u} b) (G : SimpleGraph V) :
    cost G ≤ b * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) :=
  cost_le_of_colorable_pow_two hb ((colorable_of_fintype G).mono
    (Nat.lt_pow_succ_log_self (by decide) (Fintype.card V)).le)

/-- Six bins (or fewer) with no internal edges require only three bipartite layers. -/
theorem cost_le_of_colorable_six (hb : BipartiteBound.{u} b) (hc : G.Colorable 6) :
    cost G ≤ 3 * b * Fintype.card V := by
  calc
    cost G ≤ b * Fintype.card V * 3 :=
      cost_le_of_colorable_pow_two hb (hc.mono (by decide : 6 ≤ 2 ^ 3))
    _ = 3 * b * Fintype.card V := by ring

/-- Function-valued bin labels, without first constructing a `Fin 6` coloring. -/
theorem cost_le_of_six_bins (hb : BipartiteBound.{u} b) {K : Type v} [Fintype K]
    (c : V → K) (hk : Fintype.card K ≤ 6) (h : ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y) :
    cost G ≤ 3 * b * Fintype.card V :=
  cost_le_of_colorable_six hb ((Coloring.mk c (fun hx ↦ h hx)).colorable.mono hk)

/-- Linear bipartite bound in terms of any finite support rather than the ambient order. -/
theorem cost_le_bipartite_on_support (hb : BipartiteBound.{u} b) (hG : G.IsBipartite)
    (s : Finset V) (hs : G.support ⊆ (s : Set V)) : cost G ≤ b * s.card := by
  apply (cost_le_induce_of_support_subset G s hs).trans
  have hcard : Fintype.card (s : Set V) = s.card := Fintype.card_coe s
  rw [← hcard]
  exact hb _ (hG.of_hom (Embedding.induce (s : Set V)).toHom)

/-- Logarithmic fallback on just the supporting vertices; isolated ambient vertices are free. -/
theorem cost_le_log_on_support (hb : BipartiteBound.{u} b) (G : SimpleGraph V)
    (s : Finset V) (hs : G.support ⊆ (s : Set V)) :
    cost G ≤ b * s.card * (Nat.log 2 s.card + 1) := by
  apply (cost_le_induce_of_support_subset G s hs).trans
  have hcard : Fintype.card (s : Set V) = s.card := Fintype.card_coe s
  rw [← hcard]
  exact cost_le_log_of_bipartiteBound hb _

end BinaryColoring

end Erdos184

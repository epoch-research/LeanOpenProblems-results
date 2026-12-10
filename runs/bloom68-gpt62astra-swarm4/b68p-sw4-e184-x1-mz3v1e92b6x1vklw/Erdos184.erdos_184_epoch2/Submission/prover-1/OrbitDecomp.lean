import Submission.CircuitSplit
import FormalConjecturesUtil

/-!
# From successor orbits to a cycle decomposition

An edge label records the two endpoints in order, but denotes an *unordered* edge of `G`.
`EdgeLabels.orbitPiece` takes the heads in one successor orbit as its vertices and exactly
that orbit's unordered edges as its edges. This allows different pieces to share vertices
without sharing edges and does not add isolated vertices to a piece.
-/

namespace Erdos184.OrbitDecomp

open Equiv SimpleGraph Erdos184.Circuit
open scoped Classical

variable {V α : Type*} {G : SimpleGraph V}

/-- One oriented label per unordered edge of `G`. -/
structure EdgeLabels (G : SimpleGraph V) (α : Type*) where
  tail : α → V
  head : α → V
  edgeEquiv : α ≃ G.edgeSet
  edge_spec : ∀ e, s(tail e, head e) = (edgeEquiv e).val

namespace EdgeLabels

/-- Bundle endpoint functions when the map to `G.edgeSet` is given by a bijectivity proof. -/
noncomputable def ofBijective (tail head : α → V) (hadj : ∀ e, G.Adj (tail e) (head e))
    (hb : Function.Bijective (fun e ↦ (⟨s(tail e, head e), hadj e⟩ : G.edgeSet))) : EdgeLabels G α :=
  ⟨tail, head, Equiv.ofBijective _ hb, fun _ ↦ rfl⟩

variable (L : EdgeLabels G α) (τ : Perm α) (hτ : ∀ e, L.tail (τ e) = L.head e)

/-- Each pair of endpoints is adjacent in the ambient graph. -/
theorem adj (e : α) : G.Adj (L.tail e) (L.head e) :=
  G.mem_edgeSet.mp (L.edge_spec e ▸ (L.edgeEquiv e).property)

private theorem class_pred (e : α) : cycleClass τ (τ.symm e) = cycleClass τ e := by
  simpa only [Equiv.apply_symm_apply] using (cycleClass_apply τ (τ.symm e)).symm

include hτ

private theorem head_pred (e : α) : L.head (τ.symm e) = L.tail e := by
  simpa only [Equiv.apply_symm_apply] using (hτ (τ.symm e)).symm

/-- The heads and edges in a single orbit of the successor permutation. -/
def orbitPiece (q : CycleId τ) : G.Subgraph where
  verts := {v | ∃ e, cycleClass τ e = q ∧ L.head e = v}
  Adj v w := ∃ e, cycleClass τ e = q ∧ (L.edgeEquiv e).val = s(v, w)
  adj_sub := by
    rintro v w ⟨e, _, he⟩
    exact G.mem_edgeSet.mp (he ▸ (L.edgeEquiv e).property)
  edge_vert := by
    rintro v w ⟨e, he, h⟩
    rcases Sym2.eq_iff.mp ((L.edge_spec e).trans h) with h | h
    · exact ⟨τ.symm e, (class_pred τ e).trans he, (head_pred L τ hτ e).trans h.1⟩
    · exact ⟨e, he, h.2⟩
  symm := ⟨by rintro v w ⟨e, he, h⟩; exact ⟨e, he, h.trans Sym2.eq_swap⟩⟩

/-- Only the heads visited by this orbit are included. -/
@[simp] theorem mem_orbitPiece_verts (q : CycleId τ) (v : V) :
    v ∈ (L.orbitPiece τ hτ q).verts ↔ ∃ e, cycleClass τ e = q ∧ L.head e = v := Iff.rfl

/-- Membership uses edges in the ambient `Sym2 V`, not in `Sym2 H.verts`. -/
theorem mem_orbitPiece_edgeSet (q : CycleId τ) (z : Sym2 V) :
    z ∈ (L.orbitPiece τ hτ q).edgeSet ↔ ∃ e, cycleClass τ e = q ∧ (L.edgeEquiv e).val = z := by
  induction z using Sym2.ind with | h v w => rfl

/-- An edge belongs to precisely the piece indexed by its label's orbit. -/
@[simp] theorem edge_mem_orbitPiece_iff (q : CycleId τ) (e : α) :
    (L.edgeEquiv e).val ∈ (L.orbitPiece τ hτ q).edgeSet ↔ cycleClass τ e = q := by
  rw [L.mem_orbitPiece_edgeSet]
  constructor
  · rintro ⟨f, hf, h⟩
    rwa [← L.edgeEquiv.injective (Subtype.ext h)]
  · exact fun he ↦ ⟨e, he, rfl⟩

/-- All heads in an orbit are linked by successor steps, even before assuming vertex simplicity. -/
theorem orbitPiece_connected [Finite α] (q : CycleId τ) : (L.orbitPiece τ hτ q).coe.Connected := by
  let H := L.orbitPiece τ hτ q
  let vert (e : α) (he : cycleClass τ e = q) : H.verts := ⟨L.head e, e, he, rfl⟩
  obtain ⟨a, ha⟩ := Quotient.exists_rep q
  refine (connected_iff_exists_forall_reachable H.coe).mpr ⟨vert a ha, ?_⟩
  rintro ⟨_, b, hb, rfl⟩
  refine prop_of_sameCycle (P := fun e ↦ ∀ he : cycleClass τ e = q,
    H.coe.Reachable (vert a ha) (vert e he)) ?_ (cycleClass_eq_iff.mp (ha.trans hb.symm))
    (fun _ ↦ .rfl) hb
  intro e ih he
  apply (ih ((cycleClass_apply τ e).symm.trans he)).trans
  apply SimpleGraph.Adj.reachable
  exact ⟨τ e, he, by rw [← L.edge_spec, hτ]⟩

/-- The two neighbors before and after the head of `e` differ: otherwise `e` and `τ e` would
represent the same unordered edge, and hence be the same label, forcing a loop. -/
theorem tail_ne_head_succ (e : α) : L.tail e ≠ L.head (τ e) := by
  intro h
  have he : e = τ e := by
    apply L.edgeEquiv.injective
    apply Subtype.ext
    rw [← L.edge_spec, ← L.edge_spec, hτ, ← h]
    exact Sym2.eq_swap
  exact (L.adj e).ne ((congrArg L.tail he).trans (hτ e))

/-- At a head in a vertex-simple orbit, the only neighbors are its incoming and outgoing neighbors. -/
theorem orbitPiece_neighborSet (hs : VertexSimple L.head τ) {q : CycleId τ} {e : α}
    (he : cycleClass τ e = q) :
    (L.orbitPiece τ hτ q).neighborSet (L.head e) = {L.tail e, L.head (τ e)} := by
  ext w
  change (∃ f, cycleClass τ f = q ∧ (L.edgeEquiv f).val = s(L.head e, w)) ↔
    w = L.tail e ∨ w = L.head (τ e)
  constructor
  · rintro ⟨f, hf, h⟩
    rcases Sym2.eq_iff.mp ((L.edge_spec f).trans h) with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · have hpred : τ.symm f = e :=
        hs (cycleClass_eq_iff.mp ((class_pred τ f).trans (hf.trans he.symm)))
          ((head_pred L τ hτ f).trans ht)
      have hfe : f = τ e := by simpa only [Equiv.apply_symm_apply] using congrArg τ hpred
      exact Or.inr (hh.symm.trans (congrArg L.head hfe))
    · have hfe : f = e := hs (cycleClass_eq_iff.mp (hf.trans he.symm)) hh
      exact Or.inl (ht.symm.trans (congrArg L.tail hfe))
  · rintro (rfl | rfl)
    · exact ⟨e, he, (L.edge_spec e).symm.trans Sym2.eq_swap⟩
    · exact ⟨τ e, (cycleClass_apply τ e).trans he, by rw [← L.edge_spec, hτ]⟩

/-- An orbit with no repeated head gives a 2-regular graph on its own vertices. -/
theorem orbitPiece_regular [Fintype V] (hs : VertexSimple L.head τ) (q : CycleId τ) :
    (L.orbitPiece τ hτ q).coe.IsRegularOfDegree 2 := by
  rintro ⟨_, e, he, rfl⟩
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard,
    L.orbitPiece_neighborSet τ hτ hs he]
  exact Set.ncard_pair (L.tail_ne_head_succ τ hτ e)

/-- Distinct orbits give distinct subgraphs, since each orbit owns at least one edge. -/
theorem orbitPiece_injective : Function.Injective (L.orbitPiece τ hτ) := by
  intro q r h
  obtain ⟨a, ha⟩ := Quotient.exists_rep q
  have hm := (L.edge_mem_orbitPiece_iff τ hτ q a).mpr ha
  rw [h] at hm
  exact ha.symm.trans ((L.edge_mem_orbitPiece_iff τ hτ r a).mp hm)

/-- The edge sets, rather than necessarily the vertex sets, of distinct pieces are disjoint. -/
theorem disjoint_orbitPiece_edgeSet {q r : CycleId τ} (hne : q ≠ r) :
    Disjoint (L.orbitPiece τ hτ q).edgeSet (L.orbitPiece τ hτ r).edgeSet := by
  refine Set.disjoint_left.mpr fun z hzq hzr ↦ ?_
  obtain ⟨e, he, rfl⟩ := (L.mem_orbitPiece_edgeSet τ hτ q z).mp hzq
  exact hne (he.symm.trans ((L.edge_mem_orbitPiece_iff τ hτ r e).mp hzr))

variable [Finite α]

/-- The finite family with one piece for each orbit, including no piece for an isolated vertex. -/
noncomputable def decomposition : Finset G.Subgraph :=
  letI := Fintype.ofFinite (CycleId τ)
  Finset.univ.map ⟨L.orbitPiece τ hτ, L.orbitPiece_injective τ hτ⟩

theorem mem_decomposition_iff (H : G.Subgraph) :
    H ∈ L.decomposition τ hτ ↔ ∃ q, L.orbitPiece τ hτ q = H := by
  simp [decomposition]

/-- No loss in the count: the size of the family is exactly the number of successor orbits. -/
@[simp] theorem card_decomposition : (L.decomposition τ hτ).card = cycleCount τ := by
  let _ := Fintype.ofFinite (CycleId τ)
  simp [decomposition, cycleCount, Nat.card_eq_fintype_card]

/-- The orbits partition the edges, irrespective of vertex simplicity. -/
theorem isDecomposition : IsDecomposition G (L.decomposition τ hτ) := by
  constructor
  · intro H hH K hK hne
    obtain ⟨q, rfl⟩ := (L.mem_decomposition_iff τ hτ H).mp hH
    obtain ⟨r, rfl⟩ := (L.mem_decomposition_iff τ hτ K).mp hK
    exact L.disjoint_orbitPiece_edgeSet τ hτ (fun h ↦ hne (congrArg _ h))
  · refine Set.Subset.antisymm (Set.iUnion₂_subset fun H _ ↦ H.edgeSet_subset) ?_
    intro z hz
    obtain ⟨e, he⟩ := L.edgeEquiv.surjective ⟨z, hz⟩
    let q := cycleClass τ e
    have hm := (L.mem_decomposition_iff τ hτ _).mpr ⟨q, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨_, hm, ?_⟩
    simpa only [he] using (L.edge_mem_orbitPiece_iff τ hτ q e).mpr rfl

/-- For a vertex-simple successor permutation, every member is a cycle on its own vertex type. -/
theorem decomposition_cycles [Fintype V] (hs : VertexSimple L.head τ) :
    ∀ H ∈ L.decomposition τ hτ, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2 := by
  intro H hH
  obtain ⟨q, rfl⟩ := (L.mem_decomposition_iff τ hτ H).mp hH
  exact ⟨L.orbitPiece_connected τ hτ q, L.orbitPiece_regular τ hτ hs q⟩

end EdgeLabels

/-- Transport regularity to another choice of `Fintype` for each neighbor set. This is useful
when a downstream predicate on `SimpleGraph U` is instantiated at a subgraph's `coe`. -/
theorem regular_changeInstance {i j : G.LocallyFinite} {k : ℕ}
    (h : @IsRegularOfDegree _ G i k) : @IsRegularOfDegree _ G j k :=
  Subsingleton.elim i j ▸ h

/-- Unbundled graph-conversion theorem for a bijective system of oriented edge labels. -/
theorem exists_decomposition [Fintype V] [Finite α] (G : SimpleGraph V) (tail head : α → V)
    (edges : α ≃ G.edgeSet) (hends : ∀ e, s(tail e, head e) = (edges e).val)
    (τ : Perm α) (hτ : ∀ e, tail (τ e) = head e) (hs : VertexSimple head τ) :
    ∃ D : Finset G.Subgraph, IsDecomposition G D ∧
      (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧ D.card ≤ cycleCount τ := by
  let L : EdgeLabels G α := ⟨tail, head, edges, hends⟩
  exact ⟨L.decomposition τ hτ, L.isDecomposition τ hτ, L.decomposition_cycles τ hτ hs,
    (L.card_decomposition τ hτ).le⟩

/-- When labels are edges themselves, it suffices to choose their two endpoints in order. -/
theorem exists_decomposition_edgeSet [Fintype V] (G : SimpleGraph V) (tail head : G.edgeSet → V)
    (hends : ∀ e, s(tail e, head e) = e.val) (τ : Perm G.edgeSet)
    (hτ : ∀ e, tail (τ e) = head e) (hs : VertexSimple head τ) :
    ∃ D : Finset G.Subgraph, IsDecomposition G D ∧
      (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧ D.card ≤ cycleCount τ :=
  exists_decomposition G tail head (Equiv.refl G.edgeSet) hends τ hτ hs

/-- `orient` chooses one dart over each edge; no separate equivalence or adjacency proof needed. -/
theorem exists_decomposition_of_orientation [Fintype V] (G : SimpleGraph V)
    (orient : G.edgeSet → G.Dart) (horient : ∀ e, (orient e).edge = e.val) (τ : Perm G.edgeSet)
    (hτ : ∀ e, (orient (τ e)).fst = (orient e).snd) (hs : VertexSimple (fun e ↦ (orient e).snd) τ) :
    ∃ D : Finset G.Subgraph, IsDecomposition G D ∧
      (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧ D.card ≤ cycleCount τ :=
  exists_decomposition_edgeSet G (fun e ↦ (orient e).fst) (fun e ↦ (orient e).snd) horient τ hτ hs

end Erdos184.OrbitDecomp

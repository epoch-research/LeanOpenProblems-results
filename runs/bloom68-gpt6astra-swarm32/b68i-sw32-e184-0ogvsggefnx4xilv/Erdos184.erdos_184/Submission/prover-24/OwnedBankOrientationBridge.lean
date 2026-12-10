import Submission.OwnedOrientation23
import Submission.OwnedBankGraph

/-!
# Native ownership banks and the permanent physical-edge ledger

This is an interface bridge, not a new ownership-existence or reverse-profile proof.
`owner O` extends the native edge-subtype tail to all unordered pairs.  Its fallback
chooses an endpoint of the pair itself, so no `Nonempty V` assumption is needed.
All bank identities allow an arbitrary owner-indexed `pool : V → Finset V`, with
no disjointness of pools or of terminal/internal vertex roles.  The global `used`
ledger is arbitrary and may contain nonedges or diagonals.

The native ownership contract is a half-degree lower bound, not exact balance.
-/

open scoped BigOperators

namespace OwnedBankOrientationBridge

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (O : OwnedOrientation23.Ownership G)

/-- Extend the physical-edge owner using a member of each nonedge as fallback.
Even for `V = Empty`, the domain `Sym2 V` is empty and this needs no default vertex. -/
def owner (e : Sym2 V) : V :=
  if h : e ∈ G.edgeSet then O.tail ⟨e, h⟩ else e.out.1

@[simp] theorem owner_eq_tail {e : Sym2 V} (he : e ∈ G.edgeSet) :
    owner O e = O.tail ⟨e, he⟩ := by
  simp [owner, he]

/-- In fact the extension chooses an endpoint on every unordered pair. -/
theorem owner_mem (e : Sym2 V) : owner O e ∈ e := by
  unfold owner
  split_ifs with h
  · exact O.tail_mem ⟨e, h⟩
  · exact Sym2.out_fst_mem e

/-- The endpoint-validity input of `OwnedBankGraph.reservedEdges_univ`. -/
theorem owner_mem_edgeFinset [Fintype G.edgeSet] :
    ∀ e ∈ G.edgeFinset, owner O e ∈ e :=
  fun e _ ↦ owner_mem O e

/-- The two interfaces give exactly the same ownership on physical edges. -/
theorem owns_iff {u v : V} :
    O.owns u v ↔ G.Adj u v ∧ owner O s(u, v) = u := by
  constructor
  · rintro ⟨h, ht⟩
    exact ⟨h, (owner_eq_tail O (G.mem_edgeSet.mpr h)).trans ht⟩
  · rintro ⟨h, ht⟩
    apply (O.owns_iff_tail_eq h).mpr
    rwa [owner_eq_tail O (G.mem_edgeSet.mpr h)] at ht

@[simp] theorem outNeighbors_eq (u : V) :
    OwnedBankGraph.outNeighbors G (owner O) u = O.outNeighbors u := by
  ext v
  simp only [OwnedBankGraph.mem_outNeighbors, O.mem_outNeighbors, owns_iff]

/-- Transport the existing native bound; no new orientation is constructed. -/
theorem half_degree_le_card_outNeighbors (u : V) :
    G.degree u / 2 ≤ (OwnedBankGraph.outNeighbors G (owner O) u).card := by
  rw [outNeighbors_eq]
  exact O.half_degree_le_card_outNeighbors u

variable (pool : V → Finset V)

/-- Actual unordered edges, not role-labelled copies, agree in the two APIs. -/
@[simp] theorem bank_eq_spokeBank (u : V) :
    OwnedBankGraph.bank G (owner O) pool u = O.spokeBank u (pool u) := by
  simp only [OwnedBankGraph.bank, outNeighbors_eq,
    OwnedOrientation23.Ownership.spokeBank]

theorem mk_mem_bank_iff {u v : V} :
    s(u, v) ∈ OwnedBankGraph.bank G (owner O) pool u ↔
      O.owns u v ∧ v ∈ pool u := by
  rw [OwnedBankGraph.mk_mem_bank, owns_iff]
  tauto

theorem bank_card (u : V) :
    (OwnedBankGraph.bank G (owner O) pool u).card =
      (O.outNeighbors u ∩ pool u).card := by
  rw [bank_eq_spokeBank, O.card_spokeBank]

/-- With full pools the bank is also the native unfiltered physical bank. -/
theorem bank_univ_eq_ownedEdges (u : V) :
    OwnedBankGraph.bank G (owner O) (fun _ ↦ Finset.univ) u = O.ownedEdges u := by
  simp [OwnedBankGraph.bank, O.ownedEdges_eq_image_outNeighbors]

theorem bank_univ_card_eq_edgeBank (u : V) :
    (OwnedBankGraph.bank G (owner O) (fun _ ↦ Finset.univ) u).card =
      (O.edgeBank u).card := by
  rw [bank_univ_eq_ownedEdges, O.card_ownedEdges]

/-- Identify the reserved edge union directly with the native spoke banks. -/
theorem reservedEdges_eq :
    OwnedBankGraph.reservedEdges G (owner O) pool =
      Finset.univ.biUnion (fun u ↦ O.spokeBank u (pool u)) := by
  unfold OwnedBankGraph.reservedEdges
  congr 1
  funext u
  exact bank_eq_spokeBank O pool u

theorem reservedEdges_card :
    (OwnedBankGraph.reservedEdges G (owner O) pool).card =
      ∑ u, (O.outNeighbors u ∩ pool u).card := by
  rw [OwnedBankGraph.reservedEdges_card]
  simp only [bank_card]

theorem reservedGraph_eq :
    OwnedBankGraph.reservedGraph G (owner O) pool =
      SimpleGraph.fromEdgeSet
        ((Finset.univ.biUnion (fun u ↦ O.spokeBank u (pool u)) :
          Finset (Sym2 V)) : Set (Sym2 V)) := by
  rw [OwnedBankGraph.reservedGraph, reservedEdges_eq]

theorem reservedGraph_edgeFinset
    [Fintype (OwnedBankGraph.reservedGraph G (owner O) pool).edgeSet] :
    (OwnedBankGraph.reservedGraph G (owner O) pool).edgeFinset =
      Finset.univ.biUnion (fun u ↦ O.spokeBank u (pool u)) := by
  rw [OwnedBankGraph.reservedGraph_edgeFinset, reservedEdges_eq]

/-- Reverse direction means terminal-to-owner; this is only an API identity. -/
theorem reverseRel_iff {v u : V} :
    OwnedBankGraph.reverseRel G (owner O) pool v u ↔
      O.owns u v ∧ v ∈ pool u := by
  rw [OwnedBankGraph.reverseRel_iff_bank, mk_mem_bank_iff]

theorem reservedGraph_adj_iff {u v : V} :
    (OwnedBankGraph.reservedGraph G (owner O) pool).Adj u v ↔
      (O.owns u v ∧ v ∈ pool u) ∨ (O.owns v u ∧ u ∈ pool v) := by
  rw [OwnedBankGraph.reservedGraph_adj_iff_reverse, reverseRel_iff, reverseRel_iff]
  exact or_comm

theorem reservedGraph_card
    [Fintype (OwnedBankGraph.reservedGraph G (owner O) pool).edgeSet] :
    (OwnedBankGraph.reservedGraph G (owner O) pool).edgeFinset.card =
      ∑ u, (O.outNeighbors u ∩ pool u).card := by
  rw [OwnedBankGraph.reservedGraph_edgeFinset, reservedEdges_card]

theorem residualGraph_eq :
    OwnedBankGraph.residualGraph G (owner O) pool =
      G \ SimpleGraph.fromEdgeSet
        ((Finset.univ.biUnion (fun u ↦ O.spokeBank u (pool u)) :
          Finset (Sym2 V)) : Set (Sym2 V)) := by
  rw [OwnedBankGraph.residualGraph, reservedGraph_eq]

theorem original_edge_card_partition [Fintype G.edgeSet]
    [Fintype (OwnedBankGraph.residualGraph G (owner O) pool).edgeSet] :
    (∑ u, (O.outNeighbors u ∩ pool u).card) +
        (OwnedBankGraph.residualGraph G (owner O) pool).edgeFinset.card =
      G.edgeFinset.card := by
  simpa only [bank_card] using
    OwnedBankGraph.original_edge_card_partition G (owner O) pool

/-- The native complete ownership satisfies the helper's full-pool coverage premise. -/
theorem reservedEdges_univ [Fintype G.edgeSet] :
    OwnedBankGraph.reservedEdges G (owner O) (fun _ ↦ Finset.univ) = G.edgeFinset :=
  OwnedBankGraph.reservedEdges_univ G (owner O) (owner_mem_edgeFinset O)

variable (used : Finset (Sym2 V))

@[simp] theorem usedBank_eq (u : V) :
    OwnedBankGraph.usedBank G (owner O) pool used u =
      O.spokeBank u (pool u) ∩ used := by
  rw [OwnedBankGraph.usedBank, bank_eq_spokeBank]

@[simp] theorem availableBank_eq (u : V) :
    OwnedBankGraph.availableBank G (owner O) pool used u =
      O.spokeBank u (pool u) \ used := by
  rw [OwnedBankGraph.availableBank, bank_eq_spokeBank]

@[simp] theorem availableNeighbors_eq (u : V) :
    OwnedBankGraph.availableNeighbors G (owner O) pool used u =
      (O.outNeighbors u ∩ pool u).filter (fun v ↦ s(u, v) ∉ used) := by
  rw [OwnedBankGraph.availableNeighbors, outNeighbors_eq]

theorem availableBank_card (u : V) :
    (OwnedBankGraph.availableBank G (owner O) pool used u).card =
      (O.spokeBank u (pool u)).card - (O.spokeBank u (pool u) ∩ used).card := by
  rw [OwnedBankGraph.availableBank_card, bank_eq_spokeBank, usedBank_eq]

/-- Counting native fresh terminal candidates counts exactly the unused physical spokes. -/
theorem availableNeighbors_card (u : V) :
    ((O.outNeighbors u ∩ pool u).filter (fun v ↦ s(u, v) ∉ used)).card =
      (O.spokeBank u (pool u) \ used).card := by
  simpa only [availableNeighbors_eq, availableBank_eq] using
    OwnedBankGraph.availableNeighbors_card G (owner O) pool used u

theorem availableGraph_eq :
    OwnedBankGraph.availableGraph G (owner O) pool used =
      SimpleGraph.fromEdgeSet
        (((Finset.univ.biUnion (fun u ↦ O.spokeBank u (pool u)) \ used) :
          Finset (Sym2 V)) : Set (Sym2 V)) := by
  rw [OwnedBankGraph.availableGraph, reservedEdges_eq]

theorem availableGraph_edgeFinset
    [Fintype (OwnedBankGraph.availableGraph G (owner O) pool used).edgeSet] :
    (OwnedBankGraph.availableGraph G (owner O) pool used).edgeFinset =
      (Finset.univ.biUnion (fun u ↦ O.spokeBank u (pool u))) \ used := by
  rw [OwnedBankGraph.availableGraph_edgeFinset, reservedEdges_eq]

/-- Native ownership and the permanent ledger characterize actual remaining adjacency. -/
theorem availableGraph_adj_iff {u v : V} :
    (OwnedBankGraph.availableGraph G (owner O) pool used).Adj u v ↔
      ((O.owns u v ∧ v ∈ pool u) ∨ (O.owns v u ∧ u ∈ pool v)) ∧
        s(u, v) ∉ used := by
  rw [OwnedBankGraph.availableGraph_eq_sdiff, SimpleGraph.sdiff_adj,
    reservedGraph_adj_iff, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨h, fun hm ↦ hn ⟨hm, ?_⟩⟩
    rcases h with h | h
    · exact (O.owns_adj h.1).ne
    · exact (O.owns_adj h.1).ne.symm
  · rintro ⟨h, hn⟩
    exact ⟨h, fun hm ↦ hn hm.1⟩

theorem availableGraph_card
    [Fintype (OwnedBankGraph.availableGraph G (owner O) pool used).edgeSet] :
    (OwnedBankGraph.availableGraph G (owner O) pool used).edgeFinset.card =
      ∑ u, (O.spokeBank u (pool u) \ used).card := by
  rw [OwnedBankGraph.availableGraph_edgeFinset, OwnedBankGraph.availableEdges_card]
  simp only [availableBank_eq]

end

end OwnedBankOrientationBridge

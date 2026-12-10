import Submission.OwnedReservoir
import Submission.OwnedBankGraph
import Submission.OwnedBankScales

/-!
# Canonical reservoirs as permanently consumable physical banks

This module identifies the edge-subtype ownership used by the pool sampler with
the total-owner physical-bank API. The extension to all unordered pairs requires
no inhabited vertex type. It then applies the exact natural scale margins to
actual unused banks, conditional only on the explicit spent-bank count.
-/

namespace OwnedReservoirBanks

open OwnedOrientation23 OwnedReservoir OwnedDegreeBins OwnedSpokeScales

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable section

/-- Extend the original edge owner to all unordered pairs, without choosing a
    default vertex. Every pair already supplies an endpoint. -/
def ownerOf (O : Ownership G) (e : Sym2 V) : V :=
  if he : e ∈ G.edgeSet then O.tail ⟨e, he⟩ else e.out.1

lemma ownerOf_eq_tail (O : Ownership G) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ownerOf O e = O.tail ⟨e, he⟩ := by
  simp only [ownerOf, dif_pos he]

lemma ownerOf_mem (O : Ownership G) (e : Sym2 V) : ownerOf O e ∈ e := by
  unfold ownerOf
  split_ifs with he
  · exact O.tail_mem ⟨e, he⟩
  · exact Sym2.out_fst_mem e

lemma outNeighbors_eq (O : Ownership G) (v : V) :
    OwnedBankGraph.outNeighbors G (ownerOf O) v = O.outNeighbors v := by
  ext w
  rw [OwnedBankGraph.mem_outNeighbors, O.mem_outNeighbors]
  constructor
  · rintro ⟨ha, ho⟩
    apply (O.owns_iff_tail_eq ha).mpr
    rwa [ownerOf_eq_tail O (G.mem_edgeSet.mpr ha)] at ho
  · intro ho
    have ha := O.owns_adj ho
    refine ⟨ha, ?_⟩
    rw [ownerOf_eq_tail O (G.mem_edgeSet.mpr ha)]
    exact (O.owns_iff_tail_eq ha).mp ho

/-- Each owner uses the selected pool of its canonical original-degree rank. -/
def ownerPool {q : ℕ} {O : Ownership G} (R : Reservoir q O) (v : V) : Finset V :=
  R.pool (rank (G.degree v))

lemma bank_eq {q : ℕ} {O : Ownership G} (R : Reservoir q O) (v : V) :
    OwnedBankGraph.bank G (ownerOf O) (ownerPool R) v =
      O.spokeBank v (R.pool (rank (G.degree v))) := by
  unfold OwnedBankGraph.bank Ownership.spokeBank ownerPool
  rw [outNeighbors_eq]

lemma bank_eq_of_mem_bin {q : ℕ} {O : Ownership G} (R : Reservoir q O)
    {j : ℕ} {v : V} (hv : v ∈ vertices (fun v => G.degree v) j) :
    OwnedBankGraph.bank G (ownerOf O) (ownerPool R) v = O.spokeBank v (R.pool j) := by
  rw [bank_eq, (mem_vertices (fun v => G.degree v) j v).mp hv]

lemma ownerPool_empty_of_zero_rank {q : ℕ} {O : Ownership G} (R : Reservoir q O)
    {v : V} (hv : rank (G.degree v) = 0) : ownerPool R v = ∅ := by
  unfold ownerPool
  rw [hv, R.pool_zero]

lemma initial_bank_large {q : ℕ} {O : Ownership G} (R : Reservoir q O) (v : V)
    (hpos : 0 < rank (G.degree v)) (hgood : v ∉ badVertices O R.pool) :
    8 * reserve (rank (G.degree v)) ≤
      (OwnedBankGraph.bank G (ownerOf O) (ownerPool R) v).card := by
  rw [bank_eq]
  exact R.bank_large_of_positive v hpos hgood

lemma seven_reserve_le_available {q : ℕ} {O : Ownership G} (R : Reservoir q O)
    (used : Finset (Sym2 V)) (v : V) (hpos : 0 < rank (G.degree v))
    (hgood : v ∉ badVertices O R.pool)
    (hused : (OwnedBankGraph.usedBank G (ownerOf O) (ownerPool R) used v).card ≤
      reserve (rank (G.degree v))) :
    7 * reserve (rank (G.degree v)) ≤
      (OwnedBankGraph.availableBank G (ownerOf O) (ownerPool R) used v).card :=
  OwnedBankGraph.seven_mul_le_availableBank_card G (ownerOf O) (ownerPool R)
    (initial_bank_large R v hpos hgood) hused

lemma seven_reserve_le_availableNeighbors {q : ℕ} {O : Ownership G} (R : Reservoir q O)
    (used : Finset (Sym2 V)) (v : V) (hpos : 0 < rank (G.degree v))
    (hgood : v ∉ badVertices O R.pool)
    (hused : (OwnedBankGraph.usedBank G (ownerOf O) (ownerPool R) used v).card ≤
      reserve (rank (G.degree v))) :
    7 * reserve (rank (G.degree v)) ≤
      (OwnedBankGraph.availableNeighbors G (ownerOf O) (ownerPool R) used v).card := by
  rw [OwnedBankGraph.availableNeighbors_card]
  exact seven_reserve_le_available R used v hpos hgood hused

/-- The comparable-stage list margin, with room to exclude three new internal vertices. -/
lemma comparable_candidates {q : ℕ} {O : Ownership G} (R : Reservoir q O)
    (used : Finset (Sym2 V)) (v : V) (hpos : 0 < rank (G.degree v))
    (hgood : v ∉ badVertices O R.pool)
    (hused : (OwnedBankGraph.usedBank G (ownerOf O) (ownerPool R) used v).card ≤
      reserve (rank (G.degree v))) {j : ℕ} (hjk : j ≤ rank (G.degree v)) :
    8192 * threshold j ^ 2 + 3 ≤
      (OwnedBankGraph.availableNeighbors G (ownerOf O) (ownerPool R) used v).card := by
  rw [OwnedBankGraph.availableNeighbors_card, OwnedBankGraph.availableBank_card]
  exact OwnedBankScales.fresh_comparable_candidates (initial_bank_large R v hpos hgood) hused hjk

/-- The far-stage margin uses the original six-bin gap, not a changing residual degree. -/
lemma far_candidates {q : ℕ} {O : Ownership G} (R : Reservoir q O)
    (used : Finset (Sym2 V)) (v : V) (hpos : 0 < rank (G.degree v))
    (hgood : v ∉ badVertices O R.pool)
    (hused : (OwnedBankGraph.usedBank G (ownerOf O) (ownerPool R) used v).card ≤
      reserve (rank (G.degree v))) {j : ℕ} (hjk : j + 6 ≤ rank (G.degree v)) :
    4096 * degreeBound j ^ 2 + 3 ≤
      (OwnedBankGraph.availableNeighbors G (ownerOf O) (ownerPool R) used v).card := by
  rw [OwnedBankGraph.availableNeighbors_card, OwnedBankGraph.availableBank_card]
  exact OwnedBankScales.fresh_far_candidates (initial_bank_large R v hpos hgood) hused hjk

/-- Removing three forbidden original vertices preserves the comparable candidate budget. -/
lemma comparable_candidates_avoid {q : ℕ} {O : Ownership G} (R : Reservoir q O)
    (used : Finset (Sym2 V)) (v : V) (hpos : 0 < rank (G.degree v))
    (hgood : v ∉ badVertices O R.pool)
    (hused : (OwnedBankGraph.usedBank G (ownerOf O) (ownerPool R) used v).card ≤
      reserve (rank (G.degree v))) {j : ℕ} (hjk : j ≤ rank (G.degree v))
    (forbidden : Finset V) (hforbidden : forbidden.card ≤ 3) :
    8192 * threshold j ^ 2 ≤
      (OwnedBankGraph.availableNeighbors G (ownerOf O) (ownerPool R) used v \ forbidden).card := by
  have h := comparable_candidates R used v hpos hgood hused hjk
  have hc := Finset.card_sdiff_add_card_inter
    (OwnedBankGraph.availableNeighbors G (ownerOf O) (ownerPool R) used v) forbidden
  have hi : ((OwnedBankGraph.availableNeighbors G (ownerOf O) (ownerPool R) used v) ∩
      forbidden).card ≤ forbidden.card := Finset.card_le_card Finset.inter_subset_right
  omega

/-- Removing the three internal vertices of a new four-edge path is harmless. -/
lemma far_candidates_avoid {q : ℕ} {O : Ownership G} (R : Reservoir q O)
    (used : Finset (Sym2 V)) (v : V) (hpos : 0 < rank (G.degree v))
    (hgood : v ∉ badVertices O R.pool)
    (hused : (OwnedBankGraph.usedBank G (ownerOf O) (ownerPool R) used v).card ≤
      reserve (rank (G.degree v))) {j : ℕ} (hjk : j + 6 ≤ rank (G.degree v))
    (forbidden : Finset V) (hforbidden : forbidden.card ≤ 3) :
    4096 * degreeBound j ^ 2 ≤
      (OwnedBankGraph.availableNeighbors G (ownerOf O) (ownerPool R) used v \ forbidden).card := by
  have h := far_candidates R used v hpos hgood hused hjk
  have hc := Finset.card_sdiff_add_card_inter
    (OwnedBankGraph.availableNeighbors G (ownerOf O) (ownerPool R) used v) forbidden
  have hi : ((OwnedBankGraph.availableNeighbors G (ownerOf O) (ownerPool R) used v) ∩
      forbidden).card ≤ forbidden.card := Finset.card_le_card Finset.inter_subset_right
  omega

/-- Explicit stage accounting discharges the spent-bank premise. The graph
    algorithm must supply the stated actual owned-edge consumption inequality. -/
lemma used_le_reserve_of_stages {q : ℕ} {O : Ownership G} (R : Reservoir q O)
    (used : Finset (Sym2 V)) (v : V) (near far : Finset ℕ)
    (hnear : near.card ≤ 6) (hn : ∀ i ∈ near, i ≤ rank (G.degree v))
    (hf : ∀ i ∈ far, i + 6 ≤ rank (G.degree v))
    (hspent : (OwnedBankGraph.usedBank G (ownerOf O) (ownerPool R) used v).card ≤
      (∑ i ∈ near, 2 * threshold i ^ 2) + ∑ i ∈ far, degreeBound i ^ 2) :
    (OwnedBankGraph.usedBank G (ownerOf O) (ownerPool R) used v).card ≤
      reserve (rank (G.degree v)) :=
  hspent.trans (OwnedBankScales.total_bank_use_finite hnear hn hf)

end

end OwnedReservoirBanks

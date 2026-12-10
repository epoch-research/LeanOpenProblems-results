import Submission.FarSourceData12
import Submission.OwnedReservoirBanks

/-!
# Canonical reservoir banks supply the actual far-source data

The numerical rank and all original banks come from one chosen reservoir.
Eligible edges need only avoid reserved edges and bad endpoints. Prior bank
consumption remains the actual comparable-stage ledger supplied by its caller.
-/

noncomputable section

namespace FarOwnedSourceData12

open SimpleGraph FarInsertion18 FarStarPairing FarStarPairingGraph
open OwnedOrientation23 OwnedReservoir OwnedReservoirBanks

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {q : ℕ} {O : Ownership G} (S : Reservoir q O)

/-- The least original-degree bin, never recomputed from a residual graph. -/
def rank (G : SimpleGraph V) [DecidableRel G.Adj] : V → ℕ :=
  fun v => OwnedDegreeBins.rank (G.degree v)

/-- Actual outgoing owned neighbors in the selected pool of the owner. -/
def bankN (v : V) : Finset V :=
  OwnedBankGraph.outNeighbors G (ownerOf O) v ∩ ownerPool S v

lemma bankN_adj (v a : V) (ha : a ∈ bankN S v) : G.Adj v a :=
  ((OwnedBankGraph.mem_outNeighbors G (ownerOf O)).mp (Finset.mem_inter.mp ha).1).1

@[simp] lemma spokes_bankN_eq (v : V) :
    spokes v (bankN S v) = OwnedBankGraph.bank G (ownerOf O) (ownerPool S) v := rfl

lemma bankN_pairwise : Pairwise (fun u v => Disjoint
    (spokes u (bankN S u)) (spokes v (bankN S v))) := by
  intro u v huv
  rw [spokes_bankN_eq, spokes_bankN_eq]
  exact OwnedBankGraph.bank_disjoint G (ownerOf O) (ownerPool S) huv

@[simp] lemma bankUnion_eq :
    (Finset.univ.biUnion fun u => spokes u (bankN S u)) =
      OwnedBankGraph.reservedEdges G (ownerOf O) (ownerPool S) := rfl

lemma bankN_card (v : V) : (bankN S v).card =
    (OwnedBankGraph.bank G (ownerOf O) (ownerPool S) v).card :=
  (OwnedBankGraph.bank_card G (ownerOf O) (ownerPool S) v).symm

lemma bankN_subset_pool (v : V) : bankN S v ⊆ S.pool (rank G v) :=
  Finset.inter_subset_right

omit S [DecidableEq V] in
lemma degree_le_bound (v : V) : G.degree v ≤ OwnedBankScales.D (rank G v) :=
  OwnedDegreeBins.le_degreeBound_rank (G.degree v)

variable (B : SimpleGraph V)

/-- The actual reserved graph is kept separate from every eligible edge. -/
lemma middle_bank_disjoint
    (hBreserved : Disjoint B.edgeFinset
      (OwnedBankGraph.reservedEdges G (ownerOf O) (ownerPool S))) :
    Disjoint (Finset.univ.biUnion
      (pairEdges (FarStarRemainder12.N G B (rank G)) (FarStarRemainder12.P G B (rank G))))
      (Finset.univ.biUnion fun u => spokes u (bankN S u)) := by
  rw [bankUnion_eq]
  apply hBreserved.mono_left
  intro e he
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
  have hp : e ∈ (FarStarRemainder12.F G B (rank G)).edgeFinset :=
    FarStarPairingGraph.pairEdges_subset_edgeFinset _ _ _
      (FarStarRemainder12.adj_of_mem_N G B (rank G)) i hi
  exact SimpleGraph.edgeFinset_mono (FarStarRemainder12.F_le_eligible G B (rank G)) hp

/-- Canonical graph-facing data, with all owner and original-source hypotheses
proved from actual reservoir banks and eligible-edge separation. -/
def data (hBG : B ≤ G) (prior : Finset (Sym2 V))
    (hBreserved : Disjoint B.edgeFinset
      (OwnedBankGraph.reservedEdges G (ownerOf O) (ownerPool S)))
    (hprior : prior ⊆ OwnedBankGraph.reservedEdges G (ownerOf O) (ownerPool S)) :
    SourceData G (FarSourceData12.Id G B (rank G)) :=
  FarSourceData12.data G B (rank G) hBG (bankN S) prior (bankN_adj S) (bankN_pairwise S)
    (middle_bank_disjoint S B hBreserved) hprior

variable (hBG : B ≤ G) (prior : Finset (Sym2 V))
    (hBreserved : Disjoint B.edgeFinset
      (OwnedBankGraph.reservedEdges G (ownerOf O) (ownerPool S)))
    (hprior : prior ⊆ OwnedBankGraph.reservedEdges G (ownerOf O) (ownerPool S))

local notation "D₀" => data S B hBG prior hBreserved hprior

@[simp] lemma sourceIds_eq : (D₀).sourceIds = Finset.univ := rfl
@[simp] lemma center_eq (i : FarSourceData12.Id G B (rank G)) : (D₀).center i = i.1 := rfl
@[simp] lemma N_eq : (D₀).N = bankN S := rfl
@[simp] lemma prior_eq : (D₀).prior = prior := rfl
@[simp] lemma bank_eq (v : V) :
    (D₀).bank v = OwnedBankGraph.bank G (ownerOf O) (ownerPool S) v := rfl
@[simp] lemma allBanks_eq :
    (D₀).allBanks = OwnedBankGraph.reservedEdges G (ownerOf O) (ownerPool S) := rfl

@[simp] lemma sourceMiddles_eq (i : FarSourceData12.Id G B (rank G)) :
    (D₀).sourceMiddles i =
      pairEdges (FarStarRemainder12.N G B (rank G)) (FarStarRemainder12.P G B (rank G)) i :=
  FarSourceData12.middle_pair_eq G B (rank G) i

@[simp] lemma sourceLabels_eq (i : FarSourceData12.Id G B (rank G)) :
    (D₀).sourceLabels i =
      labels (FarStarRemainder12.N G B (rank G)) (FarStarRemainder12.P G B (rank G)) i :=
  FarSourceData12.labels_triple_eq G B (rank G) i

/-- The native exact far-edge ledger, now expressed through the insertion data. -/
lemma edgeFinset_eq_parity_union_middles :
    (FarStarRemainder12.F G B (rank G)).edgeFinset =
      Finset.univ.biUnion (parityEdges (FarStarRemainder12.N G B (rank G))
        (FarStarRemainder12.P G B (rank G))) ∪ (D₀).allMiddles :=
  FarSourceData12.edgeFinset_eq_parity_union_middles G B (rank G) hBG (bankN S) prior
    (bankN_adj S) (bankN_pairwise S) (middle_bank_disjoint S B hBreserved) hprior

lemma parity_disjoint_middles :
    Disjoint (Finset.univ.biUnion (parityEdges (FarStarRemainder12.N G B (rank G))
      (FarStarRemainder12.P G B (rank G)))) (D₀).allMiddles :=
  FarSourceData12.parity_disjoint_middles G B (rank G) hBG (bankN S) prior
    (bankN_adj S) (bankN_pairwise S) (middle_bank_disjoint S B hBreserved) hprior

lemma twice_source_bin_card_le (j : ℕ) :
    2 * ((D₀).sourceIds.filter fun i => rank G ((D₀).center i) = j).card ≤
      (FarExceptionPartition9.bin (rank G) j).card * OwnedBankScales.D j := by
  cases Subsingleton.elim (inferInstance : DecidableRel G.Adj)
    (fun a b => Classical.propDecidable (G.Adj a b))
  exact FarSourceData12.twice_source_bin_card_le G B (rank G) hBG (bankN S) prior
    (bankN_adj S) (bankN_pairwise S) (middle_bank_disjoint S B hBreserved) hprior
    (fun v => degree_le_bound (G := G) v) j

lemma source_bin_label_count_le (j : ℕ) (v : V) :
    ((D₀).sourceIds.filter (fun i => rank G ((D₀).center i) = j ∧
      v ∈ (D₀).sourceLabels i)).card ≤ OwnedBankScales.D j ^ 2 := by
  cases Subsingleton.elim (inferInstance : DecidableRel G.Adj)
    (fun a b => Classical.propDecidable (G.Adj a b))
  exact FarSourceData12.source_bin_label_count_le G B (rank G) hBG (bankN S) prior
    (bankN_adj S) (bankN_pairwise S) (middle_bank_disjoint S B hBreserved) hprior
    (fun w => degree_le_bound (G := G) w) j v

/-- Nonbadness is required only for endpoints of actual eligible edges. Positive
head rank follows from the far gap, so no blanket ambient bank lower bound is used. -/
theorem bounds
    (hgood : ∀ u v, B.Adj u v → u ∉ badVertices O S.pool)
    (hquota : ∀ v, (prior ∩ OwnedBankGraph.bank G (ownerOf O) (ownerPool S) v).card ≤
      12 * OwnedBankScales.t (rank G v) ^ 2) : Bounds (D₀) (rank G) := by
  cases Subsingleton.elim (inferInstance : DecidableRel G.Adj)
    (fun a b => Classical.propDecidable (G.Adj a b))
  apply FarSourceData12.bounds G B (rank G) hBG (bankN S) prior (bankN_adj S)
    (bankN_pairwise S) (middle_bank_disjoint S B hBreserved) hprior
  · intro v
    exact degree_le_bound (G := G) v
  · simpa only [spokes_bankN_eq] using hquota
  · intro i v hv
    have hfar := FarStarPairing.heads_far
      (FarStarRemainder12.N G B (rank G)) (FarStarRemainder12.P G B (rank G)) (rank G)
      (FarStarRemainder12.far_of_mem_N G B (rank G)) i hv
    have hpos : 0 < rank G v := by omega
    have hn := FarStarPairing.heads_subset
      (FarStarRemainder12.N G B (rank G)) (FarStarRemainder12.P G B (rank G)) i hv
    have hF := FarStarRemainder12.adj_of_mem_N G B (rank G) i.1 v hn
    have hB := FarStarRemainder12.F_le_eligible G B (rank G) hF
    have hgoodv := hgood v i.1 (B.adj_symm hB)
    rw [bankN_card]
    exact OwnedReservoirBanks.initial_bank_large S v hpos hgoodv

/-- Every actual first terminal belongs to the selected pool of its owning head. -/
lemma first_mem_pool (a : Config (D₀)) :
    a.first ∈ S.pool (rank G ((D₀).left a.source)) :=
  bankN_subset_pool S _ a.first_mem

/-- Every actual last terminal belongs to the selected pool of its owning head. -/
lemma last_mem_pool (a : Config (D₀)) :
    a.last ∈ S.pool (rank G ((D₀).right a.source)) :=
  bankN_subset_pool S _ a.last_mem

/-- Both pools used by a source are indexed at least six bins above its center. -/
lemma terminal_pool_indices (a : Config (D₀)) :
    rank G ((D₀).center a.source) + 6 ≤ rank G ((D₀).left a.source) ∧
    rank G ((D₀).center a.source) + 6 ≤ rank G ((D₀).right a.source) :=
  ⟨FarSourceData12.left_far G B (rank G) a.source,
    FarSourceData12.right_far G B (rank G) a.source⟩

end FarOwnedSourceData12

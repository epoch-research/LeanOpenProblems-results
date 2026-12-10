import Submission.OwnedSpokeProfile
import Submission.OwnedBankGraph

/-!
# Graph-facing reverse-bank profiles

The relation `residualReverseRel` reverses the ORIGINAL ownership of every edge
of any `R ≤ OwnedBankGraph.reservedGraph`.  Its finite outdegree is dominated by
actual incoming owned-neighbor packets, not by a caller-supplied degree bound.
The scalar estimate is entirely delegated to `OwnedSpokeProfile`.

Rank bins may be arbitrary fibers of a function into any index type.  They are
counted at most once, automatically.  Pools may overlap, and a vertex may be both
a terminal and an owner.  No nonempty vertex type, endpoint-validity of `owner`,
separation of vertex roles, sampling hypothesis, or graph-existence premise is used.
-/

namespace OwnedSpokeGraphProfile6

open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V]

open Classical in
/-- Actual finite outgoing neighbors of a relation on the original vertex type. -/
def outNeighbors (P : V → V → Prop) (v : V) : Finset V :=
  Finset.univ.filter (P v)

@[simp] theorem mem_outNeighbors (P : V → V → Prop) {v u : V} :
    u ∈ outNeighbors P v ↔ P v u := by
  classical
  simp [outNeighbors]

/-- Natural-number outdegree; in particular no real-valued surrogate is supplied. -/
def outDegree (P : V → V → Prop) (v : V) : ℕ := (outNeighbors P v).card

/-- The squared bit-length profile of the actual finite outdegrees. -/
def profile (P : V → V → Prop) : ℝ :=
  ∑ v, (Nat.size (outDegree P v) : ℝ) ^ 2

open Classical in
theorem outDegree_eq_card_filter (P : V → V → Prop) (v : V) :
    outDegree P v = (Finset.univ.filter (P v)).card := rfl

open Classical in
theorem profile_eq_sum_card_filter (P : V → V → Prop) :
    profile P = ∑ v, (Nat.size (Finset.univ.filter (P v)).card : ℝ) ^ 2 := rfl

variable (G : SimpleGraph V) (owner : Sym2 V → V) (ownerPool : V → Finset V)

/-- Restriction of the reverse original-owner relation to the actual residual graph. -/
def residualReverseRel (R : SimpleGraph V) (v u : V) : Prop :=
  R.Adj v u ∧ OwnedBankGraph.reverseRel G owner ownerPool v u

omit [Fintype V] in
@[simp] theorem residualReverseRel_iff (R : SimpleGraph V) {v u : V} :
    residualReverseRel G owner ownerPool R v u ↔
      R.Adj v u ∧ v ∈ ownerPool u ∧ G.Adj u v ∧ owner s(u, v) = u := Iff.rfl

/-- Asymmetry comes from ownership, even when all pools and vertex roles overlap. -/
theorem residualReverseRel_asymm (R : SimpleGraph V) {v u : V}
    (h : residualReverseRel G owner ownerPool R v u) :
    ¬ residualReverseRel G owner ownerPool R u v := by
  classical
  intro h'
  exact OwnedBankGraph.reverseRel_asymm G owner ownerPool h.2 h'.2

omit [Fintype V] in
theorem residualReverseRel_irrefl (R : SimpleGraph V) (v : V) :
    ¬ residualReverseRel G owner ownerPool R v v := by
  intro h
  exact h.1.ne rfl

variable [DecidableEq V]

/-- Every actual residual edge has one of the two reverse-owner directions. -/
theorem residual_adj_iff (R : SimpleGraph V)
    (hR : R ≤ OwnedBankGraph.reservedGraph G owner ownerPool) {v u : V} :
    R.Adj v u ↔ residualReverseRel G owner ownerPool R v u ∨
      residualReverseRel G owner ownerPool R u v := by
  constructor
  · intro h
    rcases (OwnedBankGraph.reservedGraph_adj_iff_reverse G owner ownerPool).mp (hR h) with
      hdir | hdir
    · exact Or.inl ⟨h, hdir⟩
    · exact Or.inr ⟨h.symm, hdir⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1.symm

/-- The directions form an orientation of `R`, not merely a subrelation of it. -/
theorem residual_adj_iff_unique_direction (R : SimpleGraph V)
    (hR : R ≤ OwnedBankGraph.reservedGraph G owner ownerPool) {v u : V} :
    R.Adj v u ↔
      (residualReverseRel G owner ownerPool R v u ∨
        residualReverseRel G owner ownerPool R u v) ∧
      ¬ (residualReverseRel G owner ownerPool R v u ∧
        residualReverseRel G owner ownerPool R u v) := by
  rw [residual_adj_iff G owner ownerPool R hR]
  exact ⟨fun h ↦ ⟨h, fun hb ↦ residualReverseRel_asymm G owner ownerPool R hb.1 hb.2⟩,
    And.left⟩

/-- Symmetrizing the explicit residual relation recovers the entire graph `R`. -/
theorem fromRel_residualReverseRel (R : SimpleGraph V)
    (hR : R ≤ OwnedBankGraph.reservedGraph G owner ownerPool) :
    SimpleGraph.fromRel (residualReverseRel G owner ownerPool R) = R := by
  ext v u
  rw [SimpleGraph.fromRel_adj]
  constructor
  · intro h
    exact (residual_adj_iff G owner ownerPool R hR).mpr h.2
  · intro h
    exact ⟨h.ne, (residual_adj_iff G owner ownerPool R hR).mp h⟩

/-- On the actual unused reservoir, restriction is exactly deletion of the used edges. -/
theorem residualReverseRel_available_iff (used : Finset (Sym2 V)) {v u : V} :
    residualReverseRel G owner ownerPool
        (OwnedBankGraph.availableGraph G owner ownerPool used) v u ↔
      OwnedBankGraph.reverseRel G owner ownerPool v u ∧ s(v, u) ∉ used := by
  rw [residualReverseRel, ← OwnedBankGraph.fromRel_reverse_available_eq]
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨⟨_, h | h⟩, hr⟩
    · exact ⟨hr, h.2⟩
    · exact False.elim (OwnedBankGraph.reverseRel_asymm G owner ownerPool hr h.1)
  · rintro ⟨hr, hn⟩
    exact ⟨⟨hr.2.1.ne.symm, Or.inl ⟨hr, hn⟩⟩, hr⟩

/-- Original degree bounds imply the needed actual owned-neighbor bounds. -/
theorem owned_outNeighbors_card_le_degree (u : V) [Fintype (G.neighborSet u)] :
    (OwnedBankGraph.outNeighbors G owner u).card ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree u]
  apply Finset.card_le_card
  intro v hv
  exact (G.mem_neighborFinset u v).mpr ((OwnedBankGraph.mem_outNeighbors G owner).mp hv).1

section OwnerPackets

variable {J : Type*}
variable (I : Finset J) (owners : J → Finset V) (pool : J → Finset V)

open Classical in
/-- An original packet lists actual owners whose original owned neighbors contain `v`. -/
def packet (j : J) (v : V) : Finset V :=
  (owners j).filter (fun u ↦ v ∈ OwnedBankGraph.outNeighbors G owner u)

@[simp] theorem mem_packet {j : J} {v u : V} :
    u ∈ packet G owner owners j v ↔
      u ∈ owners j ∧ G.Adj u v ∧ owner s(u, v) = u := by
  classical
  simp [packet]

open Classical in
/-- The selected packet is absent unless this terminal lies in this bin's pool. -/
def selectedPacket (j : J) (v : V) : Finset V :=
  if v ∈ pool j then packet G owner owners j v else ∅

open Classical in
theorem selectedPacket_card (j : J) (v : V) :
    (selectedPacket G owner owners pool j v).card =
      if v ∈ pool j then
        ((owners j).filter (fun u ↦ v ∈ OwnedBankGraph.outNeighbors G owner u)).card else 0 := by
  by_cases hv : v ∈ pool j <;> simp [selectedPacket, packet, hv]

/-- GRAPH-FACING packet domination: every outgoing endpoint belongs to an actual
selected owner packet.  The cover hypothesis only describes pools and owner bins,
not degrees or packet sizes.  No disjointness hypotheses are needed. -/
theorem residual_outNeighbors_subset_packets (R : SimpleGraph V)
    (hcover : ∀ u, ∀ v ∈ ownerPool u,
      ∃ j ∈ I, u ∈ owners j ∧ v ∈ pool j) (v : V) :
    outNeighbors (residualReverseRel G owner ownerPool R) v ⊆
      I.biUnion (fun j ↦ selectedPacket G owner owners pool j v) := by
  classical
  intro u hu
  have h := (mem_outNeighbors _).mp hu
  obtain ⟨j, hj, huj, hvj⟩ := hcover u v h.2.1
  apply Finset.mem_biUnion.mpr
  refine ⟨j, hj, ?_⟩
  rw [selectedPacket, if_pos hvj, mem_packet]
  exact ⟨huj, h.2.2⟩

open Classical in
/-- The finite integer domination required by the scalar selected-incidence API,
proved here from graph adjacency and original ownership. -/
theorem residual_outDegree_le_packets (R : SimpleGraph V)
    (hcover : ∀ u, ∀ v ∈ ownerPool u,
      ∃ j ∈ I, u ∈ owners j ∧ v ∈ pool j) (v : V) :
    outDegree (residualReverseRel G owner ownerPool R) v ≤
      ∑ j ∈ I, if v ∈ pool j then
        ((owners j).filter (fun u ↦ v ∈ OwnedBankGraph.outNeighbors G owner u)).card else 0 := by
  calc
    _ ≤ (I.biUnion (fun j ↦ selectedPacket G owner owners pool j v)).card :=
      Finset.card_le_card
        (residual_outNeighbors_subset_packets G owner ownerPool I owners pool R hcover v)
    _ ≤ ∑ j ∈ I, (selectedPacket G owner owners pool j v).card := Finset.card_biUnion_le
    _ = _ := Finset.sum_congr rfl (fun j _ ↦ selectedPacket_card G owner owners pool j v)

/-- General finite-owner-bin profile.  The finite domination is discharged by the
preceding graph theorem; callers supply only pool coverage and ORIGINAL owner caps. -/
theorem residual_profile_le_owner_bins (R : SimpleGraph V) (index : J → ℕ)
    (hcover : ∀ u, ∀ v ∈ ownerPool u,
      ∃ j ∈ I, u ∈ owners j ∧ v ∈ pool j)
    (hcap : ∀ j ∈ I, ∀ u ∈ owners j,
      (OwnedBankGraph.outNeighbors G owner u).card ≤ DegreeGapProfile.degreeScale (index j)) :
    profile (residualReverseRel G owner ownerPool R) ≤
      (243 / 16 : ℝ) * (∑ j ∈ I, ((owners j).card : ℝ)) +
      3 * ∑ j ∈ I, ((pool j).card : ℝ) *
        ((2 * DegreeGapProfile.scaleIndex (index j) + 1 : ℕ) : ℝ) ^ 2 := by
  classical
  exact OwnedSpokeProfile.selected_incidence_profile I Finset.univ index owners
    (OwnedBankGraph.outNeighbors G owner) pool
    (outDegree (residualReverseRel G owner ownerPool R)) hcap
    (fun v _ ↦ by
      refine (residual_outDegree_le_packets G owner ownerPool I owners pool R hcover v).trans_eq ?_
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> congr)

/-- Same general-bin estimate using the actual original graph degrees. -/
theorem residual_profile_le_owner_bins_of_degree [∀ u, Fintype (G.neighborSet u)]
    (R : SimpleGraph V) (index : J → ℕ)
    (hcover : ∀ u, ∀ v ∈ ownerPool u,
      ∃ j ∈ I, u ∈ owners j ∧ v ∈ pool j)
    (hcap : ∀ j ∈ I, ∀ u ∈ owners j,
      G.degree u ≤ DegreeGapProfile.degreeScale (index j)) :
    profile (residualReverseRel G owner ownerPool R) ≤
      (243 / 16 : ℝ) * (∑ j ∈ I, ((owners j).card : ℝ)) +
      3 * ∑ j ∈ I, ((pool j).card : ℝ) *
        ((2 * DegreeGapProfile.scaleIndex (index j) + 1 : ℕ) : ℝ) ^ 2 :=
  residual_profile_le_owner_bins G owner ownerPool I owners pool R index hcover
    (fun j hj u hu ↦ (owned_outNeighbors_card_le_degree G owner u).trans (hcap j hj u hu))

end OwnerPackets

section RankBins

variable {J : Type*} (rank : V → J)

open Classical in
/-- The actual original vertices of a rank bin. -/
def rankBin (j : J) : Finset V := Finset.univ.filter (fun u ↦ rank u = j)

omit [DecidableEq V] in
@[simp] theorem mem_rankBin {j : J} {u : V} : u ∈ rankBin rank j ↔ rank u = j := by
  classical
  simp [rankBin]

omit [DecidableEq V] in
open Classical in
/-- Rank-bin cardinalities count exactly the vertices with a rank in `I`. -/
theorem sum_rankBin_card (I : Finset J) :
    (∑ j ∈ I, (rankBin rank j).card) =
      (Finset.univ.filter (fun u ↦ rank u ∈ I)).card := by
  classical
  exact Finset.sum_card_fiberwise_eq_card_filter Finset.univ I rank

omit [DecidableEq V] in
/-- No external partition/cardinality hypothesis is required. -/
theorem sum_rankBin_card_le (I : Finset J) :
    (∑ j ∈ I, (rankBin rank j).card) ≤ Fintype.card V := by
  classical
  rw [sum_rankBin_card]
  exact Finset.card_le_univ _

omit [DecidableEq V] in
theorem sum_rankBin_card_real_le (I : Finset J) :
    (∑ j ∈ I, ((rankBin rank j).card : ℝ)) ≤ Fintype.card V := by
  exact_mod_cast sum_rankBin_card_le rank I

variable (I : Finset J) (pool : J → Finset V)

omit [DecidableEq V] in
/-- Empty pools for omitted ranks suffice; isolated/unselected ranks need not be covered. -/
theorem rank_pool_cover
    (hpool : ∀ u, rank u ∉ I → pool (rank u) = ∅) :
    ∀ u, ∀ v ∈ pool (rank u), ∃ j ∈ I, u ∈ rankBin rank j ∧ v ∈ pool j := by
  classical
  intro u v hv
  have hj : rank u ∈ I := by
    by_contra hn
    simp [hpool u hn] at hv
  exact ⟨rank u, hj, (mem_rankBin rank).mpr rfl, hv⟩

open Classical in
/-- The concrete rank-specialized finite packet bound, with no abstract degree premise. -/
theorem residual_outDegree_le_rank_packets (R : SimpleGraph V)
    (hpool : ∀ u, rank u ∉ I → pool (rank u) = ∅) (v : V) :
    outDegree (residualReverseRel G owner (fun u ↦ pool (rank u)) R) v ≤
      ∑ j ∈ I, if v ∈ pool j then
        ((rankBin rank j).filter (fun u ↦ v ∈ OwnedBankGraph.outNeighbors G owner u)).card
        else 0 :=
  residual_outDegree_le_packets G owner (fun u ↦ pool (rank u)) I (rankBin rank) pool R
    (rank_pool_cover rank I pool hpool) v

/-- The reverse-bank profile is linear in the ambient order plus the actual pool charge.
`R` may be arbitrary here because the relation itself restricts to reserved edges;
`residual_orientation_profile` below asserts that it orients ALL of `R` when `R ≤ S`. -/
theorem residual_profile_le (R : SimpleGraph V) (index : J → ℕ)
    (hpool : ∀ u, rank u ∉ I → pool (rank u) = ∅)
    (hcap : ∀ j ∈ I, ∀ u ∈ rankBin rank j,
      (OwnedBankGraph.outNeighbors G owner u).card ≤ DegreeGapProfile.degreeScale (index j)) :
    profile (residualReverseRel G owner (fun u ↦ pool (rank u)) R) ≤
      (243 / 16 : ℝ) * Fintype.card V +
      3 * ∑ j ∈ I, ((pool j).card : ℝ) *
        ((2 * DegreeGapProfile.scaleIndex (index j) + 1 : ℕ) : ℝ) ^ 2 := by
  refine (residual_profile_le_owner_bins G owner (fun u ↦ pool (rank u)) I
    (rankBin rank) pool R index (rank_pool_cover rank I pool hpool) hcap).trans ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_left (sum_rankBin_card_real_le rank I)
      (by norm_num : (0 : ℝ) ≤ 243 / 16)) le_rfl

/-- Convenient original-degree version of the actual residual profile. -/
theorem residual_profile_le_of_degree [∀ u, Fintype (G.neighborSet u)]
    (R : SimpleGraph V) (index : J → ℕ)
    (hpool : ∀ u, rank u ∉ I → pool (rank u) = ∅)
    (hcap : ∀ j ∈ I, ∀ u ∈ rankBin rank j,
      G.degree u ≤ DegreeGapProfile.degreeScale (index j)) :
    profile (residualReverseRel G owner (fun u ↦ pool (rank u)) R) ≤
      (243 / 16 : ℝ) * Fintype.card V +
      3 * ∑ j ∈ I, ((pool j).card : ℝ) *
        ((2 * DegreeGapProfile.scaleIndex (index j) + 1 : ℕ) : ℝ) ^ 2 :=
  residual_profile_le G owner rank I pool R index hpool
    (fun j hj u hu ↦ (owned_outNeighbors_card_le_degree G owner u).trans (hcap j hj u hu))

/-- Main graph-facing API: an explicit orientation of EVERY `R ≤ S`, its exact
symmetrization, and the actual finite-outdegree profile.  There is no packet-domination
hypothesis, pool disjointness, role separation, or `Nonempty V` assumption. -/
theorem residual_orientation_profile (R : SimpleGraph V) (index : J → ℕ)
    (hR : R ≤ OwnedBankGraph.reservedGraph G owner (fun u ↦ pool (rank u)))
    (hpool : ∀ u, rank u ∉ I → pool (rank u) = ∅)
    (hcap : ∀ j ∈ I, ∀ u ∈ rankBin rank j,
      (OwnedBankGraph.outNeighbors G owner u).card ≤ DegreeGapProfile.degreeScale (index j)) :
    let P := residualReverseRel G owner (fun u ↦ pool (rank u)) R
    (∀ v u, P v u → ¬ P u v) ∧
    (∀ v u, R.Adj v u ↔ P v u ∨ P u v) ∧
    SimpleGraph.fromRel P = R ∧
    profile P ≤ (243 / 16 : ℝ) * Fintype.card V +
      3 * ∑ j ∈ I, ((pool j).card : ℝ) *
        ((2 * DegreeGapProfile.scaleIndex (index j) + 1 : ℕ) : ℝ) ^ 2 := by
  refine ⟨fun _ _ ↦ residualReverseRel_asymm G owner _ R,
    fun _ _ ↦ residual_adj_iff G owner _ R hR,
    fromRel_residualReverseRel G owner _ R hR, ?_⟩
  exact residual_profile_le G owner rank I pool R index hpool hcap

/-- Main API with caps on actual original graph degrees, not just owned outneighbors. -/
theorem residual_orientation_profile_of_degree [∀ u, Fintype (G.neighborSet u)]
    (R : SimpleGraph V) (index : J → ℕ)
    (hR : R ≤ OwnedBankGraph.reservedGraph G owner (fun u ↦ pool (rank u)))
    (hpool : ∀ u, rank u ∉ I → pool (rank u) = ∅)
    (hcap : ∀ j ∈ I, ∀ u ∈ rankBin rank j,
      G.degree u ≤ DegreeGapProfile.degreeScale (index j)) :
    let P := residualReverseRel G owner (fun u ↦ pool (rank u)) R
    (∀ v u, P v u → ¬ P u v) ∧
    (∀ v u, R.Adj v u ↔ P v u ∨ P u v) ∧
    SimpleGraph.fromRel P = R ∧
    profile P ≤ (243 / 16 : ℝ) * Fintype.card V +
      3 * ∑ j ∈ I, ((pool j).card : ℝ) *
        ((2 * DegreeGapProfile.scaleIndex (index j) + 1 : ℕ) : ℝ) ^ 2 :=
  residual_orientation_profile G owner rank I pool R index hR hpool
    (fun j hj u hu ↦ (owned_outNeighbors_card_le_degree G owner u).trans (hcap j hj u hu))

/-- The actual permanently-unused reservoir, for an arbitrary physical used-edge ledger. -/
theorem available_orientation_profile_of_degree [∀ u, Fintype (G.neighborSet u)]
    (used : Finset (Sym2 V)) (index : J → ℕ)
    (hpool : ∀ u, rank u ∉ I → pool (rank u) = ∅)
    (hcap : ∀ j ∈ I, ∀ u ∈ rankBin rank j,
      G.degree u ≤ DegreeGapProfile.degreeScale (index j)) :
    let R := OwnedBankGraph.availableGraph G owner (fun u ↦ pool (rank u)) used
    let P := residualReverseRel G owner (fun u ↦ pool (rank u)) R
    (∀ v u, P v u → ¬ P u v) ∧
    (∀ v u, R.Adj v u ↔ P v u ∨ P u v) ∧
    SimpleGraph.fromRel P = R ∧
    profile P ≤ (243 / 16 : ℝ) * Fintype.card V +
      3 * ∑ j ∈ I, ((pool j).card : ℝ) *
        ((2 * DegreeGapProfile.scaleIndex (index j) + 1 : ℕ) : ℝ) ^ 2 :=
  residual_orientation_profile_of_degree G owner rank I pool _ index
    (OwnedBankGraph.availableGraph_le_reserved G owner _ used) hpool hcap

/-- Covering all attained ranks, INCLUDING rank zero, avoids any pool-support premise.
In particular no special treatment of the lowest bin is silently assumed. -/
theorem residual_orientation_profile_ranks [DecidableEq J] [∀ u, Fintype (G.neighborSet u)]
    (R : SimpleGraph V) (index : J → ℕ)
    (hR : R ≤ OwnedBankGraph.reservedGraph G owner (fun u ↦ pool (rank u)))
    (hcap : ∀ u, G.degree u ≤ DegreeGapProfile.degreeScale (index (rank u))) :
    let P := residualReverseRel G owner (fun u ↦ pool (rank u)) R
    (∀ v u, P v u → ¬ P u v) ∧
    (∀ v u, R.Adj v u ↔ P v u ∨ P u v) ∧
    SimpleGraph.fromRel P = R ∧
    profile P ≤ (243 / 16 : ℝ) * Fintype.card V +
      3 * ∑ j ∈ Finset.univ.image rank, ((pool j).card : ℝ) *
        ((2 * DegreeGapProfile.scaleIndex (index j) + 1 : ℕ) : ℝ) ^ 2 := by
  apply residual_orientation_profile_of_degree G owner rank (Finset.univ.image rank)
    pool R index hR
  · intro u hu
    exact False.elim (hu (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩))
  · intro j _ u hu
    simpa only [(mem_rankBin rank).mp hu] using hcap u

end RankBins

end

end OwnedSpokeGraphProfile6

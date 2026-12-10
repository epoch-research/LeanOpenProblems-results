import Submission.OwnedSpokeGraphProfile6
import Submission.OwnedSpokeProfile4

/-!
# Quartic graph-facing reverse-bank profile for OP4

The orientation and actual finite packet domination are exactly those of
`OwnedSpokeGraphProfile6`.  Only the final scalar call changes to the published
quartic `OwnedSpokeProfile4.selected_incidence_profile`.  This companion does not
construct a sampler, duplicate the scalar estimates, or assert a decomposition.
-/

namespace OwnedSpokeGraphProfile6

open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V]

/-- Fourth-power profile of the same actual natural-number outdegrees. -/
def profile4 (P : V → V → Prop) : ℝ :=
  ∑ v, (Nat.size (outDegree P v) : ℝ) ^ 4

open Classical in
theorem profile4_eq_sum_card_filter (P : V → V → Prop) :
    profile4 P = ∑ v, (Nat.size (Finset.univ.filter (P v)).card : ℝ) ^ 4 := rfl

variable [DecidableEq V]
variable (G : SimpleGraph V) (owner : Sym2 V → V)

/-- General owner-bin quartic bound, with actual graph packet domination proved in
`residual_outDegree_le_packets`, not left as a hypothesis. -/
theorem residual_profile4_le_owner_bins {J : Type*}
    (ownerPool : V → Finset V) (I : Finset J)
    (owners : J → Finset V) (pool : J → Finset V) (R : SimpleGraph V) (index : J → ℕ)
    (hcover : ∀ u, ∀ v ∈ ownerPool u,
      ∃ j ∈ I, u ∈ owners j ∧ v ∈ pool j)
    (hcap : ∀ j ∈ I, ∀ u ∈ owners j,
      (OwnedBankGraph.outNeighbors G owner u).card ≤ DegreeGapProfile.degreeScale (index j)) :
    profile4 (residualReverseRel G owner ownerPool R) ≤
      (26244 : ℝ) * (∑ j ∈ I, ((owners j).card : ℝ)) +
      64 * ∑ j ∈ I, ((pool j).card : ℝ) *
        ((2 * DegreeGapProfile.scaleIndex (index j) + 1 : ℕ) : ℝ) ^ 4 := by
  classical
  exact OwnedSpokeProfile4.selected_incidence_profile I Finset.univ index owners
    (OwnedBankGraph.outNeighbors G owner) pool
    (outDegree (residualReverseRel G owner ownerPool R)) hcap
    (fun v _ ↦ by
      refine (residual_outDegree_le_packets G owner ownerPool I owners pool R hcover v).trans_eq ?_
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> congr)

variable {J : Type*} (rank : V → J) (I : Finset J) (pool : J → Finset V)

/-- Actual rank bins contribute at most the ambient order, with arbitrary overlapping pools. -/
theorem residual_profile4_le (R : SimpleGraph V) (index : J → ℕ)
    (hpool : ∀ u, rank u ∉ I → pool (rank u) = ∅)
    (hcap : ∀ j ∈ I, ∀ u ∈ rankBin rank j,
      (OwnedBankGraph.outNeighbors G owner u).card ≤ DegreeGapProfile.degreeScale (index j)) :
    profile4 (residualReverseRel G owner (fun u ↦ pool (rank u)) R) ≤
      (26244 : ℝ) * Fintype.card V +
      64 * ∑ j ∈ I, ((pool j).card : ℝ) *
        ((2 * DegreeGapProfile.scaleIndex (index j) + 1 : ℕ) : ℝ) ^ 4 := by
  refine (residual_profile4_le_owner_bins G owner (fun u ↦ pool (rank u)) I
    (rankBin rank) pool R index (rank_pool_cover rank I pool hpool) hcap).trans ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_left (sum_rankBin_card_real_le rank I)
      (by norm_num : (0 : ℝ) ≤ 26244)) le_rfl

/-- The quartic profile needs only convenient caps on actual ORIGINAL graph degrees. -/
theorem residual_profile4_le_of_degree [∀ u, Fintype (G.neighborSet u)]
    (R : SimpleGraph V) (index : J → ℕ)
    (hpool : ∀ u, rank u ∉ I → pool (rank u) = ∅)
    (hcap : ∀ j ∈ I, ∀ u ∈ rankBin rank j,
      G.degree u ≤ DegreeGapProfile.degreeScale (index j)) :
    profile4 (residualReverseRel G owner (fun u ↦ pool (rank u)) R) ≤
      (26244 : ℝ) * Fintype.card V +
      64 * ∑ j ∈ I, ((pool j).card : ℝ) *
        ((2 * DegreeGapProfile.scaleIndex (index j) + 1 : ℕ) : ℝ) ^ 4 :=
  residual_profile4_le G owner rank I pool R index hpool
    (fun j hj u hu ↦ (owned_outNeighbors_card_le_degree G owner u).trans (hcap j hj u hu))

/-- OP4-facing actual orientation and profile of EVERY `R ≤ S`, using owned-neighbor caps. -/
theorem residual_orientation_profile4 (R : SimpleGraph V) (index : J → ℕ)
    (hR : R ≤ OwnedBankGraph.reservedGraph G owner (fun u ↦ pool (rank u)))
    (hpool : ∀ u, rank u ∉ I → pool (rank u) = ∅)
    (hcap : ∀ j ∈ I, ∀ u ∈ rankBin rank j,
      (OwnedBankGraph.outNeighbors G owner u).card ≤ DegreeGapProfile.degreeScale (index j)) :
    let P := residualReverseRel G owner (fun u ↦ pool (rank u)) R
    (∀ v u, P v u → ¬ P u v) ∧
    (∀ v u, R.Adj v u ↔ P v u ∨ P u v) ∧
    SimpleGraph.fromRel P = R ∧
    profile4 P ≤ (26244 : ℝ) * Fintype.card V +
      64 * ∑ j ∈ I, ((pool j).card : ℝ) *
        ((2 * DegreeGapProfile.scaleIndex (index j) + 1 : ℕ) : ℝ) ^ 4 := by
  refine ⟨fun _ _ ↦ residualReverseRel_asymm G owner _ R,
    fun _ _ ↦ residual_adj_iff G owner _ R hR,
    fromRel_residualReverseRel G owner _ R hR, ?_⟩
  exact residual_profile4_le G owner rank I pool R index hpool hcap

/-- OP4-facing version with actual original-degree caps. -/
theorem residual_orientation_profile4_of_degree [∀ u, Fintype (G.neighborSet u)]
    (R : SimpleGraph V) (index : J → ℕ)
    (hR : R ≤ OwnedBankGraph.reservedGraph G owner (fun u ↦ pool (rank u)))
    (hpool : ∀ u, rank u ∉ I → pool (rank u) = ∅)
    (hcap : ∀ j ∈ I, ∀ u ∈ rankBin rank j,
      G.degree u ≤ DegreeGapProfile.degreeScale (index j)) :
    let P := residualReverseRel G owner (fun u ↦ pool (rank u)) R
    (∀ v u, P v u → ¬ P u v) ∧
    (∀ v u, R.Adj v u ↔ P v u ∨ P u v) ∧
    SimpleGraph.fromRel P = R ∧
    profile4 P ≤ (26244 : ℝ) * Fintype.card V +
      64 * ∑ j ∈ I, ((pool j).card : ℝ) *
        ((2 * DegreeGapProfile.scaleIndex (index j) + 1 : ℕ) : ℝ) ^ 4 :=
  residual_orientation_profile4 G owner rank I pool R index hR hpool
    (fun j hj u hu ↦ (owned_outNeighbors_card_le_degree G owner u).trans (hcap j hj u hu))

/-- Quartic orientation/profile for the exact unused physical-edge graph, for ANY ledger. -/
theorem available_orientation_profile4_of_degree [∀ u, Fintype (G.neighborSet u)]
    (used : Finset (Sym2 V)) (index : J → ℕ)
    (hpool : ∀ u, rank u ∉ I → pool (rank u) = ∅)
    (hcap : ∀ j ∈ I, ∀ u ∈ rankBin rank j,
      G.degree u ≤ DegreeGapProfile.degreeScale (index j)) :
    let R := OwnedBankGraph.availableGraph G owner (fun u ↦ pool (rank u)) used
    let P := residualReverseRel G owner (fun u ↦ pool (rank u)) R
    (∀ v u, P v u → ¬ P u v) ∧
    (∀ v u, R.Adj v u ↔ P v u ∨ P u v) ∧
    SimpleGraph.fromRel P = R ∧
    profile4 P ≤ (26244 : ℝ) * Fintype.card V +
      64 * ∑ j ∈ I, ((pool j).card : ℝ) *
        ((2 * DegreeGapProfile.scaleIndex (index j) + 1 : ℕ) : ℝ) ^ 4 :=
  residual_orientation_profile4_of_degree G owner rank I pool _ index
    (OwnedBankGraph.availableGraph_le_reserved G owner _ used) hpool hcap

/-- Cover all attained ranks, including zero, to remove the pool-support premise. -/
theorem residual_orientation_profile4_ranks [DecidableEq J] [∀ u, Fintype (G.neighborSet u)]
    (R : SimpleGraph V) (index : J → ℕ)
    (hR : R ≤ OwnedBankGraph.reservedGraph G owner (fun u ↦ pool (rank u)))
    (hcap : ∀ u, G.degree u ≤ DegreeGapProfile.degreeScale (index (rank u))) :
    let P := residualReverseRel G owner (fun u ↦ pool (rank u)) R
    (∀ v u, P v u → ¬ P u v) ∧
    (∀ v u, R.Adj v u ↔ P v u ∨ P u v) ∧
    SimpleGraph.fromRel P = R ∧
    profile4 P ≤ (26244 : ℝ) * Fintype.card V +
      64 * ∑ j ∈ Finset.univ.image rank, ((pool j).card : ℝ) *
        ((2 * DegreeGapProfile.scaleIndex (index j) + 1 : ℕ) : ℝ) ^ 4 := by
  apply residual_orientation_profile4_of_degree G owner rank (Finset.univ.image rank)
    pool R index hR
  · intro u hu
    exact False.elim (hu (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩))
  · intro j _ u hu
    simpa only [(mem_rankBin rank).mp hu] using hcap u

end

end OwnedSpokeGraphProfile6

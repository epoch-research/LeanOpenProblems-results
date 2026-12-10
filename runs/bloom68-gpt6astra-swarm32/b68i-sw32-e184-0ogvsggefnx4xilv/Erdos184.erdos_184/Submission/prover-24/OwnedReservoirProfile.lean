import Submission.OwnedReservoirBanks
import Submission.OwnedSpokeGraphProfile6Higher

/-!
# Uniform reverse profiles for the canonical owned reservoir

For the actual reservoir chosen on any finite graph, every subgraph of its
reserved edges has an explicit reverse orientation of quartic bit-length profile
at most `26500 * |V|`. The sampler, original-degree caps, finite rank support,
shifted numerical scales, and weighted pool budget are all discharged here.
-/

namespace OwnedReservoirProfile

open OwnedOrientation23 OwnedReservoir OwnedReservoirBanks OwnedDegreeBins OwnedSpokeScales

lemma scaleIndex_shift (j : ℕ) : DegreeGapProfile.scaleIndex (j + 18) = exponent j := by
  unfold DegreeGapProfile.scaleIndex exponent
  calc
    4 * 2 ^ (j + 18) = 2 ^ (j + 18) * 2 ^ 2 := by omega
    _ = 2 ^ ((j + 18) + 2) := (Nat.pow_add _ _ _).symm
    _ = 2 ^ (j + 20) := by rfl

lemma degreeScale_shift (j : ℕ) : DegreeGapProfile.degreeScale (j + 18) = degreeBound j := by
  unfold DegreeGapProfile.degreeScale degreeBound
  rw [scaleIndex_shift]

lemma profileFactor_cast (j : ℕ) :
    ((2 * DegreeGapProfile.scaleIndex (j + 18) + 1 : ℕ) : ℝ) = profileFactor j := by
  rw [scaleIndex_shift]
  unfold profileFactor
  push_cast
  rfl

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable section

/-- The original physical bank graph for the canonical reservoir. -/
abbrev reservedGraph {O : Ownership G} (R : Reservoir 4 O) : SimpleGraph V :=
  OwnedBankGraph.reservedGraph G (ownerOf O) (ownerPool R)

/-- The exact unused physical bank graph after any permanent edge ledger. -/
abbrev unusedGraph {O : Ownership G} (R : Reservoir 4 O)
    (used : Finset (Sym2 V)) : SimpleGraph V :=
  OwnedBankGraph.availableGraph G (ownerOf O) (ownerPool R) used

/-- Restrict the bank's reverse orientation to an actual residual graph. -/
abbrev reverseOrientation {O : Ownership G} (R : Reservoir 4 O)
    (Q : SimpleGraph V) : V → V → Prop :=
  OwnedSpokeGraphProfile6.residualReverseRel G (ownerOf O) (ownerPool R) Q

lemma poolProfile_le_four_card {O : Ownership G} (R : Reservoir 4 O) :
    (∑ j ∈ positiveIndices (fun v => G.degree v),
      (R.pool j).card * profileFactor j ^ 4) ≤ 4 * (Fintype.card V : ℝ) := by
  calc
    _ ≤ poolMass (G := G) 4 R.pool := by
      apply Finset.sum_le_sum
      intro j _
      have hw : profileFactor j ^ 4 ≤ poolPowerWeight 4 j := by
        exact le_add_of_nonneg_left
          (add_nonneg (sq_nonneg _) (farPoolWeight_nonneg j))
      calc
        (R.pool j).card * profileFactor j ^ 4 =
            profileFactor j ^ 4 * (R.pool j).card := mul_comm _ _
        _ ≤ poolPowerWeight 4 j * (R.pool j).card :=
          mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)
    _ ≤ _ := R.poolMass_le_four_card

/-- Every actual subgraph of the selected reserved graph has a uniformly linear
    quartic profile. No packet, degree-scale, or pool-support premise remains. -/
theorem residual_orientation_profile {O : Ownership G} (R : Reservoir 4 O)
    (Q : SimpleGraph V) (hQ : Q ≤ reservedGraph R) :
    let P := reverseOrientation R Q
    (∀ v u, P v u → ¬ P u v) ∧
    (∀ v u, Q.Adj v u ↔ P v u ∨ P u v) ∧
    SimpleGraph.fromRel P = Q ∧
    OwnedSpokeGraphProfile6.profile4 P ≤ 26500 * (Fintype.card V : ℝ) := by
  have hcap : ∀ j ∈ positiveIndices (fun v => G.degree v),
      ∀ v ∈ OwnedSpokeGraphProfile6.rankBin (fun v => rank (G.degree v)) j,
      G.degree v ≤ DegreeGapProfile.degreeScale (j + 18) := by
    intro j _ v hv
    have he := (OwnedSpokeGraphProfile6.mem_rankBin (fun v => rank (G.degree v))).mp hv
    have hu := le_degreeBound_rank (G.degree v)
    simpa only [he, degreeScale_shift] using hu
  have h := OwnedSpokeGraphProfile6.residual_orientation_profile4_of_degree
    G (ownerOf O) (fun v => rank (G.degree v))
    (positiveIndices (fun v => G.degree v)) R.pool Q (fun j => j + 18) hQ
    (fun v hv => R.empty_off _ hv) hcap
  rcases h with ⟨ha, he, hfrom, hp⟩
  refine ⟨ha, he, hfrom, ?_⟩
  have hp' : OwnedSpokeGraphProfile6.profile4 (reverseOrientation R Q) ≤
      (26244 : ℝ) * Fintype.card V +
      64 * ∑ j ∈ positiveIndices (fun v => G.degree v),
        (R.pool j).card * profileFactor j ^ 4 := by
    have hP : reverseOrientation R Q =
        OwnedSpokeGraphProfile6.residualReverseRel G (ownerOf O)
          (fun v => R.pool (rank (G.degree v))) Q := rfl
    rw [hP]
    simpa only [profileFactor_cast] using hp
  have hm := poolProfile_le_four_card R
  linarith

/-- In particular, permanently consumed banks can be removed without any
    hypothesis on the ledger beyond it being a finite set of physical edges. -/
theorem unused_orientation_profile {O : Ownership G} (R : Reservoir 4 O)
    (used : Finset (Sym2 V)) :
    let Q := unusedGraph R used
    let P := reverseOrientation R Q
    (∀ v u, P v u → ¬ P u v) ∧
    (∀ v u, Q.Adj v u ↔ P v u ∨ P u v) ∧
    SimpleGraph.fromRel P = Q ∧
    OwnedSpokeGraphProfile6.profile4 P ≤ 26500 * (Fintype.card V : ℝ) :=
  residual_orientation_profile R _
    (OwnedBankGraph.availableGraph_le_reserved G (ownerOf O) (ownerPool R) used)

/-- The whole reservoir-and-reverse-profile statement is unconditional for finite graphs. -/
theorem exists_owned_reservoir_profiles (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (O : Ownership G) (R : Reservoir 4 O),
      ∀ (Q : SimpleGraph V), Q ≤ reservedGraph R →
        let P := reverseOrientation R Q
        (∀ v u, P v u → ¬ P u v) ∧
        (∀ v u, Q.Adj v u ↔ P v u ∨ P u v) ∧
        SimpleGraph.fromRel P = Q ∧
        OwnedSpokeGraphProfile6.profile4 P ≤ 26500 * (Fintype.card V : ℝ) := by
  obtain ⟨O, ⟨R⟩⟩ := exists_owned_reservoir G (q := 4) (by decide)
  exact ⟨O, R, fun Q hQ => residual_orientation_profile R Q hQ⟩

end

end OwnedReservoirProfile

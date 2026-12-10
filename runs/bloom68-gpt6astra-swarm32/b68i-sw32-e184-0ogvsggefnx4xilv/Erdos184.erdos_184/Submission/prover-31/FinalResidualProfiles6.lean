import Submission.OrientationUnionProfile
import Submission.FarExceptionActual9
import Submission.OwnedReservoirProfile
import Submission.ComparablePreprocessing

/-!
# Actual final-residual orientation profiles

The three physical graphs are the original-degree far-exception graph, the
parked graph of an already constructed comparable-preprocessing batch, and any
subgraph of the SAME supplied quartic owned reservoir.  Their orientations and
profiles are obtained from the actual component APIs, not assumed by the caller.
Only physical edge-set disjointness is required; vertex supports may overlap.

`mainFinalCleanup6` uses the existing union/restriction theorem once.  It proves
an orientation and its actual quartic binary-length outdegree profile, with no
OP or decomposition conclusion.  The batch is an input: this module makes no
unconditional CFS approximation or preprocessing-existence claim.
-/

namespace FinalResidualProfiles6

open scoped BigOperators

universe u v

/-- The single union charge for the three actual component profile constants. -/
theorem cleanup_constant :
    (64 : ℝ) * (6561 / 8 + 19683 / 2 + 26500) = 2378344 := by
  norm_num

open Classical in
/-- Turn a tail-first relation into its actual finite outgoing-neighbor sets.
The arguments of `P` are deliberately not reversed. -/
theorem isOrientation_filter {V : Type u} [Fintype V] {G : SimpleGraph V}
    (P : V → V → Prop)
    (ha : ∀ v u, P v u → ¬ P u v)
    (he : ∀ v u, G.Adj v u ↔ P v u ∨ P u v) :
    OrientationUnionProfile.IsOrientation G (fun v => Finset.univ.filter (P v)) := by
  constructor
  · intro v u
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using he v u
  · intro v u
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ha v u

/-- A three-graph specialization of the existing finite-union theorem.
This only assembles its finite indexing premises; the union and restriction
proofs and their single factor `64` are reused unchanged. -/
theorem exists_three_remainder_orientation {V : Type u} [Fintype V]
    (X Y Q R : SimpleGraph V) (NX NY NQ : V → Finset V) (cX cY cQ : ℝ)
    (hX : OrientationUnionProfile.IsOrientation X NX)
    (hY : OrientationUnionProfile.IsOrientation Y NY)
    (hQ : OrientationUnionProfile.IsOrientation Q NQ)
    (hXY : Disjoint X.edgeSet Y.edgeSet)
    (hXQ : Disjoint X.edgeSet Q.edgeSet)
    (hYQ : Disjoint Y.edgeSet Q.edgeSet)
    (hR : R ≤ (X ⊔ Y) ⊔ Q)
    (hpX : (∑ v, (Nat.size ((NX v).card) : ℝ) ^ 4) ≤ cX)
    (hpY : (∑ v, (Nat.size ((NY v).card) : ℝ) ^ 4) ≤ cY)
    (hpQ : (∑ v, (Nat.size ((NQ v).card) : ℝ) ^ 4) ≤ cQ) :
    ∃ N : V → Finset V, OrientationUnionProfile.IsOrientation R N ∧
      (∑ v, (Nat.size ((N v).card) : ℝ) ^ 4) ≤ 64 * (cX + cY + cQ) := by
  classical
  let graphs : Fin 3 → SimpleGraph V := ![X, Y, Q]
  let neighbors : Fin 3 → V → Finset V := ![NX, NY, NQ]
  let costs : Fin 3 → ℝ := ![cX, cY, cQ]
  have ho : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      OrientationUnionProfile.IsOrientation (graphs j) (neighbors j) := by
    intro j _
    fin_cases j
    · exact hX
    · exact hY
    · exact hQ
  have hd : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))
      (fun j => (graphs j).edgeSet) := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hXY
    · exact hXQ
    · exact hXY.symm
    · exact (hij rfl).elim
    · exact hYQ
    · exact hXQ.symm
    · exact hYQ.symm
    · exact (hij rfl).elim
  have hsup : (Finset.univ : Finset (Fin 3)).sup graphs = (X ⊔ Y) ⊔ Q := by
    rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} from rfl]
    simp [graphs, sup_assoc]
  have hc : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      (∑ v, (Nat.size ((neighbors j v).card) : ℝ) ^ 4) ≤ costs j := by
    intro j _
    fin_cases j
    · exact hpX
    · exact hpY
    · exact hpQ
  obtain ⟨N, hN, hp⟩ := OrientationUnionProfile.exists_remainder_orientation
    Finset.univ graphs neighbors R costs ho hd (by rwa [hsup]) hc
  refine ⟨N, hN, ?_⟩
  simpa [Fin.sum_univ_three, costs] using hp

section Actual

variable {V : Type u} [Fintype V] [DecidableEq V]
  {I : Type v} [Fintype I]
  {G B : SimpleGraph V} [DecidableRel G.Adj]
  {O : OwnedOrientation23.Ownership G}
  {H : I → G.Subgraph} {q : I → ℕ} {K : ℝ}

open Classical in
/-- The final actual residual has a genuine orientation of quartic profile at
most `2378344 * |V|`.  All component orientation/profile premises are discharged
from the actual exception graph, actual batch, and the supplied `res` itself.
No nonemptiness, vertex-disjointness, or owner-usage cap is required. -/
theorem mainFinalCleanup6 (res : OwnedReservoir.Reservoir 4 O)
    (batch : ComparablePreprocessing.Batch H q K) (Q R : SimpleGraph V)
    (hBG : B ≤ G) (hQ : Q ≤ OwnedReservoirProfile.reservedGraph res)
    (hsupport : (∑ j, Fintype.card (H j).verts) ≤ 6 * Fintype.card V)
    (hXY : Disjoint (FarExceptionActual9.exceptions G B).edgeSet batch.parked.edgeSet)
    (hXQ : Disjoint (FarExceptionActual9.exceptions G B).edgeSet Q.edgeSet)
    (hYQ : Disjoint batch.parked.edgeSet Q.edgeSet)
    (hR : R ≤ (FarExceptionActual9.exceptions G B ⊔ batch.parked) ⊔ Q) :
    ∃ N : V → Finset V, OrientationUnionProfile.IsOrientation R N ∧
      (∑ v, (Nat.size ((N v).card) : ℝ) ^ 4) ≤ 2378344 * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨PX, hXa, hXe, _, hXp⟩ :=
    FarExceptionActual9.exceptions_orientation_profile hBG
  have hXo := isOrientation_filter PX hXa hXe
  have hYo : OrientationUnionProfile.IsOrientation batch.parked batch.outNeighbors :=
    ⟨batch.parked_adj_iff_neighbors, fun _ _ h => batch.neighbors_asymm h⟩
  have hYp : (∑ v, (Nat.size ((batch.outNeighbors v).card) : ℝ) ^ 4) ≤
      (19683 / 2 : ℝ) * Fintype.card V := by
    simpa only [ComparablePreprocessing.Batch.outdegree] using
      batch.parked_profile_le_six_nat hsupport
  obtain ⟨hQa, hQe, _, hQp⟩ :=
    OwnedReservoirProfile.residual_orientation_profile res Q hQ
  have hQo := isOrientation_filter (OwnedReservoirProfile.reverseOrientation res Q) hQa hQe
  have hQp' : (∑ v, (Nat.size
      (Finset.univ.filter (OwnedReservoirProfile.reverseOrientation res Q v)).card : ℝ) ^ 4) ≤
      26500 * (Fintype.card V : ℝ) := by
    simpa only [OwnedSpokeGraphProfile6.profile4_eq_sum_card_filter] using hQp
  obtain ⟨N, hN, hp⟩ := exists_three_remainder_orientation
    (FarExceptionActual9.exceptions G B) batch.parked Q R
    (fun v => Finset.univ.filter (PX v)) batch.outNeighbors
    (fun v => Finset.univ.filter (OwnedReservoirProfile.reverseOrientation res Q v))
    ((6561 / 8 : ℝ) * Fintype.card V) ((19683 / 2 : ℝ) * Fintype.card V)
    (26500 * (Fintype.card V : ℝ)) hXo hYo hQo hXY hXQ hYQ hR hXp hYp hQp'
  refine ⟨N, hN, hp.trans_eq ?_⟩
  rw [← add_mul, ← add_mul, ← mul_assoc, cleanup_constant]

open Classical in
/-- After an arbitrary permanent physical-edge ledger, the unused reservoir
is automatically a subgraph of the SAME reserved graph.  No bound on `used`
or on an owner's spent bank is needed for this profile theorem. -/
theorem mainFinalCleanup6_unused (res : OwnedReservoir.Reservoir 4 O)
    (batch : ComparablePreprocessing.Batch H q K) (used : Finset (Sym2 V))
    (R : SimpleGraph V) (hBG : B ≤ G)
    (hsupport : (∑ j, Fintype.card (H j).verts) ≤ 6 * Fintype.card V)
    (hXY : Disjoint (FarExceptionActual9.exceptions G B).edgeSet batch.parked.edgeSet)
    (hXQ : Disjoint (FarExceptionActual9.exceptions G B).edgeSet
      (OwnedReservoirProfile.unusedGraph res used).edgeSet)
    (hYQ : Disjoint batch.parked.edgeSet (OwnedReservoirProfile.unusedGraph res used).edgeSet)
    (hR : R ≤ (FarExceptionActual9.exceptions G B ⊔ batch.parked) ⊔
      OwnedReservoirProfile.unusedGraph res used) :
    ∃ N : V → Finset V, OrientationUnionProfile.IsOrientation R N ∧
      (∑ v, (Nat.size ((N v).card) : ℝ) ^ 4) ≤ 2378344 * (Fintype.card V : ℝ) := by
  exact mainFinalCleanup6 res batch (OwnedReservoirProfile.unusedGraph res used) R hBG
    (OwnedBankGraph.availableGraph_le_reserved G (OwnedReservoirBanks.ownerOf O)
      (OwnedReservoirBanks.ownerPool res) used) hsupport hXY hXQ hYQ hR

end Actual

end FinalResidualProfiles6

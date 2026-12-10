import Submission.OwnedCanonicalLedger20.InitialFootprint
import Submission.FarExceptionActual9
import Submission.OwnedComparable2
import Submission.ComparableAssembly32.Preprocess

/-!
# Canonical source records in the complete physical final ledger

The original graph, ownership and reservoir are fixed. Initial deletion is stage
19's actual deletion at the fixed low-bin cutoff. The comparable, exceptional-X
and remaining-far graphs use the same canonical ORIGINAL-degree ranks and gap 6.
No rank, scale, degree, partition or orientation certificate is a caller input.
-/

namespace OwnedCanonicalLedger20

open SimpleGraph

universe u

noncomputable section

variable {V : Type u} [Fintype V]

/-- The two canonical rank APIs are literally the same original-degree rank. -/
theorem rho_eq_actualRank (G : SimpleGraph V) :
    OwnedComparable2.rho G = FarExceptionActual9.rank G := rfl

/-- Canonical comparable pieces and the far partition have the same comparable
source, not just equal edge counts or a merely isomorphic graph. -/
theorem comparable_eq_farComparable (G B : SimpleGraph V) :
    OwnedComparable2.comparable G B =
      FarExceptionPartition9.comparableGraph B (FarExceptionActual9.rank G) 6 :=
  OwnedComparable2.comparable_eq_of_adj_iff G B _
    (FarExceptionPartition9.comparableGraph_adj_iff B (FarExceptionActual9.rank G) 6)

/-- Actual remaining far edges after removing X. This abbreviation makes no
new choices and keeps the original graph in the packet threshold definition. -/
abbrev farSource (G B : SimpleGraph V) : SimpleGraph V :=
  FarExceptionPartition9.remainderGraph G B (FarExceptionActual9.rank G)
    OwnedBankScales.D 6

@[simp] theorem farSource_eq_remainder (G B : SimpleGraph V) :
    farSource G B = FarExceptionPartition9.remainderGraph G B
      (OwnedComparable2.rho G) OwnedBankScales.D 6 := rfl

variable [DecidableEq V]

open Classical in
/-- The exact C/X/F physical partition, proved from peer 9, with C identified
with peer 2's canonical source. Even B = bottom is allowed. -/
theorem cxf_partition (G B : SimpleGraph V) :
    OwnedFinalLedger20.Partition3 B.edgeFinset
      (OwnedComparable2.comparable G B).edgeFinset
      (FarExceptionActual9.exceptions G B).edgeFinset (farSource G B).edgeFinset := by
  rw [comparable_eq_farComparable]
  exact OwnedFinalLedger20.partition3_of_graphs _ _ _ _
    (FarExceptionPartition9.comparable_disjoint_exception G B
      (FarExceptionActual9.rank G) OwnedBankScales.D 6)
    (FarExceptionPartition9.comparable_disjoint_remainder G B
      (FarExceptionActual9.rank G) OwnedBankScales.D 6)
    (FarExceptionPartition9.exception_disjoint_remainder G B
      (FarExceptionActual9.rank G) OwnedBankScales.D 6)
    (FarExceptionPartition9.graph_partition G B
      (FarExceptionActual9.rank G) OwnedBankScales.D 6)

variable {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ} {O : OwnedOrientation23.Ownership G}
  (R : OwnedReservoir.Reservoir q O) (k : ℕ)

open Classical in
/-- Stage 19's reserved graph and the phase scheduler's permanent banks are the
same physical original edges of the same reservoir. -/
theorem reserved_edgeFinset_eq_banks :
    (OwnedInitialStage19.reserved R).edgeFinset = ComparableAssembly32.banks R := by
  rw [OwnedInitialStage19.reserved, OwnedBankGraph.reservedGraph_edgeFinset,
    ComparableAssembly32.banks_eq_canonical]
  rfl

open Classical in
/-- The second physical partition for the actual eligible graph of the same
reservoir; no external eligible-edge partition is assumed. -/
theorem eligible_partition :
    OwnedFinalLedger20.Partition3 (OwnedInitialStage19.eligible R k).edgeFinset
      (OwnedComparable2.comparable G (OwnedInitialStage19.eligible R k)).edgeFinset
      (FarExceptionActual9.exceptions G (OwnedInitialStage19.eligible R k)).edgeFinset
      (farSource G (OwnedInitialStage19.eligible R k)).edgeFinset :=
  cxf_partition G (OwnedInitialStage19.eligible R k)

omit [DecidableEq V] in
/-- The canonical original rank is independent of the neighbor-finset
finiteness/decidability instances used by the caller. -/
theorem actualRank_eq_native (v : V) :
    FarExceptionActual9.rank G v = OwnedDegreeBins.rank (G.degree v) := by
  simp only [FarExceptionActual9.rank, SimpleGraph.degree, SimpleGraph.neighborFinset,
    Set.toFinset_card, ← Nat.card_eq_fintype_card]

omit [DecidableEq V] in
/-- A native-degree form of the far source, for consumers whose rank abbreviation
exposes the original adjacency decision. No far-token module is needed here. -/
theorem farSource_eq_native_remainder (B : SimpleGraph V) :
    farSource G B = FarExceptionPartition9.remainderGraph G B
      (fun v => OwnedDegreeBins.rank (G.degree v)) OwnedBankScales.D 6 := by
  have hr : FarExceptionActual9.rank G =
      (fun v => OwnedDegreeBins.rank (G.degree v)) := funext actualRank_eq_native
  change FarExceptionPartition9.remainderGraph G B
    (FarExceptionActual9.rank G) OwnedBankScales.D 6 = _
  rw [hr]


variable {K : ℝ}
  (A : ComparableAssembly32.Preprocess.Output R (OwnedInitialStage19.eligible R k)
    (OwnedInitialStage19.eligible_le R k) (k + 1) K)

open Classical in
/-- The supplied, already-chosen preprocessing output partitions C into its
actual paid footprint, parked Y, and the exact source family consumed by phases.
Peer 32's cover is P ∪ Fc ∪ Y; the ledger order is P ∪ Y ∪ Fc. -/
theorem comparable_partition :
    OwnedFinalLedger20.Partition3
      (OwnedComparable2.comparable G (OwnedInitialStage19.eligible R k)).edgeFinset
      (GlobalDecomposition26.footprint A.batch.paidUnion) A.batch.parked.edgeFinset
      ((OwnedComparable2.indices G (k + 1)).biUnion (fun j => (A.F j).edgeFinset)) := by
  refine ⟨A.batch.footprint_disjoint_parked, A.paid_disjoint_sources,
    A.sources_disjoint_parked.symm, ?_⟩
  calc
    _ = GlobalDecomposition26.footprint A.batch.paidUnion ∪
        (OwnedComparable2.indices G (k + 1)).biUnion (fun j => (A.F j).edgeFinset) ∪
        A.batch.parked.edgeFinset := by ac_rfl
    _ = _ := A.footprint_cover

variable (SC SF : Finset (Sym2 V))

open Classical in
/-- Complete physical ledger from the SAME actual records. `A` is supplied once;
this constructor neither samples a reservoir nor reruns CFS/preprocessing.
The only extra proofs are sequential physical spoke freshness. -/
def ofRecords
    (hSC : SC ⊆ (OwnedInitialStage19.reserved R).edgeFinset)
    (hSF : SF ⊆ (OwnedInitialStage19.reserved R).edgeFinset \ SC) :
    OwnedFinalLedger20.Ledger G.edgeFinset :=
  OwnedFinalLedger20.Ledger.ofSequential (initial_partition R k)
    (eligible_partition R k) (comparable_partition R k A) hSC hSF

open Classical in
/-- The same constructor accepting the scheduler's bank notation directly. No
new reserve or source record is chosen during this notational conversion. -/
def ofBankRecords (hSC : SC ⊆ ComparableAssembly32.banks R)
    (hSF : SF ⊆ ComparableAssembly32.banks R \ SC) :
    OwnedFinalLedger20.Ledger G.edgeFinset :=
  ofRecords R k A SC SF
    (by simpa only [reserved_edgeFinset_eq_banks] using hSC)
    (by simpa only [reserved_edgeFinset_eq_banks] using hSF)

variable (hSC : open Classical in SC ⊆ (OwnedInitialStage19.reserved R).edgeFinset)
  (hSF : open Classical in SF ⊆ (OwnedInitialStage19.reserved R).edgeFinset \ SC)

open Classical in
@[simp] theorem ofRecords_reserve :
    (ofRecords R k A SC SF hSC hSF).reserve =
      (OwnedInitialStage19.reserved R).edgeFinset := rfl

open Classical in
@[simp] theorem ofRecords_initial :
    (ofRecords R k A SC SF hSC hSF).initial =
      (OwnedInitialStage19.paid R k).edgeFinset := rfl

open Classical in
@[simp] theorem ofRecords_eligible :
    (ofRecords R k A SC SF hSC hSF).eligible =
      (OwnedInitialStage19.eligible R k).edgeFinset := rfl

open Classical in
@[simp] theorem ofRecords_comparable :
    (ofRecords R k A SC SF hSC hSF).comparable =
      (OwnedComparable2.comparable G (OwnedInitialStage19.eligible R k)).edgeFinset := rfl

open Classical in
@[simp] theorem ofRecords_parkedX :
    (ofRecords R k A SC SF hSC hSF).parkedX =
      (FarExceptionActual9.exceptions G (OwnedInitialStage19.eligible R k)).edgeFinset := rfl

open Classical in
@[simp] theorem ofRecords_far :
    (ofRecords R k A SC SF hSC hSF).far =
      (farSource G (OwnedInitialStage19.eligible R k)).edgeFinset := rfl

open Classical in
@[simp] theorem ofRecords_cfsPaid :
    (ofRecords R k A SC SF hSC hSF).cfsPaid =
      GlobalDecomposition26.footprint A.batch.paidUnion := rfl

open Classical in
@[simp] theorem ofRecords_parkedY :
    (ofRecords R k A SC SF hSC hSF).parkedY =
      A.batch.parked.edgeFinset := rfl

open Classical in
@[simp] theorem ofRecords_compRemaining :
    (ofRecords R k A SC SF hSC hSF).compRemaining =
      (OwnedComparable2.indices G (k + 1)).biUnion (fun j => (A.F j).edgeFinset) := rfl

open Classical in
@[simp] theorem ofRecords_compSpokes :
    (ofRecords R k A SC SF hSC hSF).compSpokes =
      SC := rfl

open Classical in
@[simp] theorem ofRecords_farSpokes :
    (ofRecords R k A SC SF hSC hSF).farSpokes =
      SF := rfl

open Classical in
/-- Actual unused reserve after both permanently consumed spoke sets. -/
@[simp] theorem unusedReserve_source :
    (ofRecords R k A SC SF hSC hSF).unusedReserve =
      (OwnedInitialStage19.reserved R).edgeFinset \ (SC ∪ SF) := rfl

open Classical in
/-- Exact physical final residual, in the source records needed by the one
orientation-profile cleanup. Nothing else remains, and spent spokes do not return. -/
@[simp] theorem residual_source :
    (ofRecords R k A SC SF hSC hSF).residual =
      (FarExceptionActual9.exceptions G (OwnedInitialStage19.eligible R k)).edgeFinset ∪
      A.batch.parked.edgeFinset ∪
      ((OwnedInitialStage19.reserved R).edgeFinset \ (SC ∪ SF)) := rfl

open Classical in
/-- The same identity with sequential physical deletion, useful for a far phase
that receives the reserve remaining after the comparable phase. -/
theorem residual_source_sequential :
    (ofRecords R k A SC SF hSC hSF).residual =
      (FarExceptionActual9.exceptions G (OwnedInitialStage19.eligible R k)).edgeFinset ∪
      A.batch.parked.edgeFinset ∪
      (((OwnedInitialStage19.reserved R).edgeFinset \ SC) \ SF) := by
  rw [residual_source]
  ext e
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

open Classical in
/-- The remaining reserve is the existing physical bank graph after consumption,
not a freshly sampled bank graph or a copy with role-labelled edges. -/
theorem unusedReserve_availableGraph :
    (OwnedBankGraph.availableGraph G (OwnedBankOrientationBridge.owner O)
      (OwnedInitialStage19.ownerPool R) (SC ∪ SF)).edgeFinset =
      (ofRecords R k A SC SF hSC hSF).unusedReserve := by
  rw [unusedReserve_source, OwnedInitialStage19.reserved,
    OwnedBankGraph.reservedGraph_edgeFinset, OwnedBankGraph.availableGraph_edgeFinset]

open Classical in
/-- All three actual cleanup sources are physically edge-disjoint and their
union is exactly the ledger residual graph. -/
theorem residual_components :
    let X := FarExceptionActual9.exceptions G (OwnedInitialStage19.eligible R k)
    let Y := A.batch.parked
    let U := OwnedBankGraph.availableGraph G (OwnedBankOrientationBridge.owner O)
      (OwnedInitialStage19.ownerPool R) (SC ∪ SF)
    Disjoint X Y ∧ Disjoint X U ∧ Disjoint Y U ∧
      X ⊔ Y ⊔ U = (ofRecords R k A SC SF hSC hSF).residualGraph := by
  exact (ofRecords R k A SC SF hSC hSF).residual_components _ _ _ rfl rfl
    (unusedReserve_availableGraph R k A SC SF hSC hSF)

open Classical in
/-- Graph-level source identity for the final cleanup call. For q = 4 the last
summand is definitionally the canonical reservoir profile's `unusedGraph`. -/
theorem residualGraph_source :
    (ofRecords R k A SC SF hSC hSF).residualGraph =
      FarExceptionActual9.exceptions G (OwnedInitialStage19.eligible R k) ⊔
      A.batch.parked ⊔
      OwnedBankGraph.availableGraph G (OwnedBankOrientationBridge.owner O)
        (OwnedInitialStage19.ownerPool R) (SC ∪ SF) :=
  (residual_components R k A SC SF hSC hSF).2.2.2.symm

include hSC hSF in
open Classical in
/-- Set-level disjointness for the actual three cleanup sources, as expected by
orientation-profile consumers. -/
theorem residual_edgeSets_disjoint :
    let X := FarExceptionActual9.exceptions G (OwnedInitialStage19.eligible R k)
    let Y := A.batch.parked
    let U := OwnedBankGraph.availableGraph G (OwnedBankOrientationBridge.owner O)
      (OwnedInitialStage19.ownerPool R) (SC ∪ SF)
    Disjoint X.edgeSet Y.edgeSet ∧ Disjoint X.edgeSet U.edgeSet ∧
      Disjoint Y.edgeSet U.edgeSet := by
  have h := residual_components R k A SC SF hSC hSF
  exact ⟨SimpleGraph.disjoint_edgeSet.mpr h.1,
    SimpleGraph.disjoint_edgeSet.mpr h.2.1, SimpleGraph.disjoint_edgeSet.mpr h.2.2.1⟩

include hSC hSF in
open Classical in
/-- The literal X/Y/unused-bank graph is still a subgraph of the original G. -/
theorem residual_sources_le :
    FarExceptionActual9.exceptions G (OwnedInitialStage19.eligible R k) ⊔
      A.batch.parked ⊔
      OwnedBankGraph.availableGraph G (OwnedBankOrientationBridge.owner O)
        (OwnedInitialStage19.ownerPool R) (SC ∪ SF) ≤ G := by
  rw [← residualGraph_source R k A SC SF hSC hSF]
  exact (ofRecords R k A SC SF hSC hSF).residualGraph_le

open Classical in
/-- The original edge set is exhausted by the four actual payment sources and
this one actual residual. All cross-source ledger obligations are internal. -/
theorem paid_union_residual_source :
    Finset.univ.biUnion (ofRecords R k A SC SF hSC hSF).paid ∪
      (FarExceptionActual9.exceptions G (OwnedInitialStage19.eligible R k)).edgeFinset ∪
      A.batch.parked.edgeFinset ∪
      ((OwnedInitialStage19.reserved R).edgeFinset \ (SC ∪ SF)) = G.edgeFinset := by
  simpa only [residual_source, Finset.union_assoc] using
    (ofRecords R k A SC SF hSC hSF).paid_union_residual


open Classical in
/-- The four native output families have the ledger's payment footprints using
only the three algorithm-output footprint equalities. The second family is
literally the paid union stored in the supplied preprocessing record. -/
theorem four_footprints (DI DC DF : Finset G.Subgraph)
    (hI : GlobalDecomposition26.footprint DI = (OwnedInitialStage19.paid R k).edgeFinset)
    (hC : GlobalDecomposition26.footprint DC =
      (OwnedComparable2.indices G (k + 1)).biUnion (fun j => (A.F j).edgeFinset) ∪ SC)
    (hF : GlobalDecomposition26.footprint DF =
      (farSource G (OwnedInitialStage19.eligible R k)).edgeFinset ∪ SF) :
    ∀ i : Fin 4, GlobalDecomposition26.footprint (![DI, A.batch.paidUnion, DC, DF] i) =
      (ofRecords R k A SC SF hSC hSF).paid i := by
  intro i
  fin_cases i
  · exact hI
  · rfl
  · exact hC
  · exact hF


end

end OwnedCanonicalLedger20

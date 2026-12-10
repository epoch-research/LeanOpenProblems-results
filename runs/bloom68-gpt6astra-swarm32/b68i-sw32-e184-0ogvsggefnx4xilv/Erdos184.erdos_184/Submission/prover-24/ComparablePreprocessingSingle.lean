import Submission.CFSHundred
import Submission.CFSInterface
import Submission.CFSPartition
import Submission.HighDegreeParking
import Submission.GlobalDecomposition26

/-!
# Actual CFS preprocessing on one original vertex support

The input approximation is explicit.  One hundred CFS rounds are run on `H.coe`,
not on the ambient spanning graph.  The resulting pieces are flattened without
adding isolated vertices, and the sparse residual is split by concrete
high-degree parking.  No decomposition or residual certificate is assumed.
-/

open scoped BigOperators

namespace ComparablePreprocessing

open SimpleGraph
open DegreeGapProfile (degreeScale scaleIndex)

universe u v

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

open Classical in
/-- The literal allowed-piece predicate used by the final decomposition. -/
def RawGood (H : G.Subgraph) : Prop :=
  (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1

open Classical in
lemma rawGood_iff_globalGood (H : G.Subgraph) :
    RawGood H ↔ GlobalDecomposition26.Good H.coe := by
  simp only [RawGood, GlobalDecomposition26.Good, IsRegularOfDegree, degree,
    neighborFinset, Set.toFinset_card, edgeFinset_card, ← Nat.card_eq_fintype_card]

open Classical in
lemma degreeScale_pos (q : ℕ) : 0 < degreeScale q := by
  unfold degreeScale
  positivity

open Classical in
/-- Ten index increments raise a degree scale to the 1024th power. -/
lemma degreeScale_add_ten (q : ℕ) :
    degreeScale (q + 10) = degreeScale q ^ (1024 : ℕ) := by
  unfold degreeScale scaleIndex
  rw [pow_add, ← pow_mul]
  congr 1
  norm_num
  ring

open Classical in
/-- The exact real root required by the hundred-round CFS estimate. -/
lemma degreeScale_rpow (q : ℕ) :
    (degreeScale (q + 10) : ℝ) ^ ((1 : ℝ) / 1024) = (degreeScale q : ℝ) := by
  rw [degreeScale_add_ten, Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg (degreeScale q))]
  norm_num

open Classical in
/-- The fixed CFS threshold follows from `q ≥ 8`; it is not an input certificate. -/
lemma cfs_threshold {q : ℕ} (hq : 8 ≤ q) :
    (30 : ℝ) ^ (81920 : ℕ) ≤ (degreeScale (q + 10) : ℝ) := by
  apply CFSApproximation.hundred_round_threshold_le_dyadic_base.trans
  simp only [degreeScale, Nat.cast_pow, Nat.cast_ofNat]
  apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  calc
    (2 : ℕ) ^ 20 = 4 * 2 ^ 18 := by norm_num
    _ ≤ 4 * 2 ^ (q + 10) :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    _ = scaleIndex (q + 10) := rfl

open Classical in
/-- A stage contains the actual subtype packing constructed by CFS.  Its
residual budget is recorded as an integer inequality, suitable for handshaking. -/
structure Stage (H : G.Subgraph) (q : ℕ) (K : ℝ) where
  packing : CFSApproximation.Packing H.coe
  paid_bound : (packing.pieces.card : ℝ) ≤
    100 * (1 + 2 * K) * Fintype.card H.verts
  residual_bound : packing.residual.edgeFinset.card ≤
    Fintype.card H.verts * degreeScale q

open Classical in
/-- Actual CFS application on the original declared support, including all
scale arithmetic and the conversion of its real edge budget to a natural one. -/
theorem exists_stage {K : ℝ}
    (happrox : CFSApproximation.OrderApproximation.{u} K ((1 : ℝ) / 10))
    (hK : 0 ≤ K) (H : G.Subgraph) {q : ℕ} (hq : 8 ≤ q)
    (hmax : (H.coe.maxDegree : ℝ) ≤ (degreeScale (q + 10) : ℝ) ^ (32 : ℕ)) :
    Nonempty (Stage H q K) := by
  obtain ⟨P, hP, hR⟩ := happrox.hundred_rounds_of_maxDegree hK H.coe
    (cfs_threshold hq) hmax
  rw [degreeScale_rpow] at hR
  exact ⟨⟨P, hP, by exact_mod_cast hR⟩⟩

open Classical in
/-- A chosen actual CFS stage; no input packing or edge partition is required. -/
noncomputable def stage {K : ℝ}
    (happrox : CFSApproximation.OrderApproximation.{u} K ((1 : ℝ) / 10))
    (hK : 0 ≤ K) (H : G.Subgraph) {q : ℕ} (hq : 8 ≤ q)
    (hmax : (H.coe.maxDegree : ℝ) ≤ (degreeScale (q + 10) : ℝ) ^ (32 : ℕ)) :
    Stage H q K := Classical.choice (exists_stage happrox hK H hq hmax)

open Classical in
/-- The natural-number maximum-degree input is an equivalent convenient caller API. -/
theorem exists_stage_of_nat_maxDegree {K : ℝ}
    (happrox : CFSApproximation.OrderApproximation.{u} K ((1 : ℝ) / 10))
    (hK : 0 ≤ K) (H : G.Subgraph) {q : ℕ} (hq : 8 ≤ q)
    (hmax : H.coe.maxDegree ≤ degreeScale (q + 10) ^ (32 : ℕ)) :
    Nonempty (Stage H q K) :=
  exists_stage happrox hK H hq (by exact_mod_cast hmax)

open Classical in
/-- Retain a declared original support when regarding a spanning subgraph as an
ambient subgraph.  This is used for residuals, never for the paid cycles. -/
def onSupport (H : G.Subgraph) (Q : SimpleGraph V) (hQ : Q ≤ H.spanningCoe) : G.Subgraph where
  verts := H.verts
  Adj := Q.Adj
  adj_sub := fun ha => H.adj_sub (hQ ha)
  edge_vert := fun ha => H.edge_vert (hQ ha)
  symm := Q.symm

omit [Fintype V] in
open Classical in
@[simp] lemma onSupport_verts (H : G.Subgraph) (Q : SimpleGraph V) (hQ : Q ≤ H.spanningCoe) :
    (onSupport H Q hQ).verts = H.verts := rfl

omit [Fintype V] in
open Classical in
@[simp] lemma onSupport_spanningCoe (H : G.Subgraph) (Q : SimpleGraph V)
    (hQ : Q ≤ H.spanningCoe) : (onSupport H Q hQ).spanningCoe = Q := rfl

omit [Fintype V] in
open Classical in
lemma onSupport_le (H : G.Subgraph) (Q : SimpleGraph V) (hQ : Q ≤ H.spanningCoe) :
    onSupport H Q hQ ≤ H := ⟨Set.Subset.rfl, hQ⟩

omit [Fintype V] in
open Classical in
@[simp] lemma onSupport_edgeSet (H : G.Subgraph) (Q : SimpleGraph V)
    (hQ : Q ≤ H.spanningCoe) : (onSupport H Q hQ).edgeSet = Q.edgeSet := rfl

open Classical in
/-- Degrees on the declared subtype equal the actual ambient degrees. -/
lemma onSupport_coe_degree (H : G.Subgraph) (Q : SimpleGraph V)
    (hQ : Q ≤ H.spanningCoe) (v : (onSupport H Q hQ).verts) :
    (onSupport H Q hQ).coe.degree v = Q.degree v.val := by
  rw [Subgraph.coe_degree, ← Subgraph.degree_spanningCoe]
  rfl

open Classical in
lemma onSupport_degree_zero (H : G.Subgraph) (Q : SimpleGraph V)
    (hQ : Q ≤ H.spanningCoe) {v : V} (hv : v ∉ H.verts) : Q.degree v = 0 := by
  change (onSupport H Q hQ).spanningCoe.degree v = 0
  rw [Subgraph.degree_spanningCoe]
  exact Subgraph.degree_of_notMem_verts hv

namespace Stage

variable {H : G.Subgraph} {q : ℕ} {K : ℝ} (S : Stage H q K)

open Classical in
/-- Genuine ambient pieces, on their own vertex supports inside `H.verts`. -/
noncomputable def paid : Finset G.Subgraph :=
  S.packing.pieces.image Subgraph.coeSubgraph

open Classical in
/-- The actual CFS residual, embedded into the original ambient vertex type. -/
def residual : SimpleGraph V := CFSApproximation.residualLift S.packing

open Classical in
/-- The graph to be passed to local comparable absorption. -/
noncomputable def low : SimpleGraph V :=
  HighDegreeParking.lowGraph S.residual (degreeScale q ^ 2)

open Classical in
/-- The original edges put aside for the final single profile call. -/
noncomputable def parked : SimpleGraph V :=
  HighDegreeParking.parkedGraph S.residual (degreeScale q ^ 2)

open Classical in
lemma paid_good {A : G.Subgraph} (hA : A ∈ S.paid) : RawGood A := by
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hA
  have hg := CFSApproximation.good_flatten (S.packing.good J hJ)
  simpa only [RawGood, CFSApproximation.Good, IsRegularOfDegree, degree,
    neighborFinset, Set.toFinset_card, edgeFinset_card, ← Nat.card_eq_fintype_card] using hg

open Classical in
lemma paid_globalGood {A : G.Subgraph} (hA : A ∈ S.paid) :
    GlobalDecomposition26.Good A.coe := (rawGood_iff_globalGood A).mp (S.paid_good hA)

open Classical in
lemma paid_le {A : G.Subgraph} (hA : A ∈ S.paid) : A ≤ H := by
  obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hA
  exact Subgraph.coeSubgraph_le J

open Classical in
lemma paid_verts_subset {A : G.Subgraph} (hA : A ∈ S.paid) : A.verts ⊆ H.verts :=
  (S.paid_le hA).1

open Classical in
lemma paid_edges_subset {A : G.Subgraph} (hA : A ∈ S.paid) : A.edgeSet ⊆ H.edgeSet :=
  Subgraph.edgeSet_mono (S.paid_le hA)

open Classical in
lemma paid_card_le : (S.paid.card : ℝ) ≤
    100 * (1 + 2 * K) * Fintype.card H.verts := by
  exact (show (S.paid.card : ℝ) ≤ S.packing.pieces.card by
    exact_mod_cast (Finset.card_image_le : S.paid.card ≤ S.packing.pieces.card)).trans S.paid_bound

open Classical in
lemma paid_pairwise : Set.PairwiseDisjoint (S.paid : Set G.Subgraph) Subgraph.edgeSet :=
  CFSApproximation.local_pairwise S.packing

open Classical in
lemma residual_le : S.residual ≤ H.spanningCoe :=
  CFSApproximation.residualLift_le S.packing

open Classical in
lemma residual_le_ambient : S.residual ≤ G := S.residual_le.trans H.spanningCoe_le

open Classical in
lemma residual_edges_subset : S.residual.edgeSet ⊆ H.edgeSet :=
  CFSApproximation.residualLift_edgeSet_subset S.packing

open Classical in
lemma residual_edge_card : S.residual.edgeFinset.card =
    S.packing.residual.edgeFinset.card := by
  calc
    S.residual.edgeFinset.card = S.residual.edgeSet.ncard :=
      (CFSApproximation.edgeSet_ncard S.residual).symm
    _ = S.packing.residual.edgeSet.ncard :=
      CFSApproximation.residualLift_edge_count S.packing
    _ = S.packing.residual.edgeFinset.card :=
      CFSApproximation.edgeSet_ncard S.packing.residual

open Classical in
lemma residual_card_le : S.residual.edgeFinset.card ≤ Fintype.card H.verts * degreeScale q := by
  rw [S.residual_edge_card]
  exact S.residual_bound

open Classical in
/-- The factor two in the degree-mass bound is retained explicitly. -/
lemma residual_mass_le : 2 * S.residual.edgeFinset.card ≤
    (2 * Fintype.card H.verts) * degreeScale q := by
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 S.residual_card_le

open Classical in
lemma low_le_residual : S.low ≤ S.residual :=
  HighDegreeParking.lowGraph_le S.residual _

open Classical in
lemma parked_le_residual : S.parked ≤ S.residual :=
  HighDegreeParking.parkedGraph_le S.residual _

open Classical in
lemma low_le : S.low ≤ H.spanningCoe := S.low_le_residual.trans S.residual_le

open Classical in
lemma parked_le : S.parked ≤ H.spanningCoe := S.parked_le_residual.trans S.residual_le

open Classical in
lemma low_le_ambient : S.low ≤ G := S.low_le.trans H.spanningCoe_le

open Classical in
lemma parked_le_ambient : S.parked ≤ G := S.parked_le.trans H.spanningCoe_le

open Classical in
lemma low_edges_subset : S.low.edgeSet ⊆ H.edgeSet :=
  (edgeSet_mono S.low_le_residual).trans S.residual_edges_subset

open Classical in
lemma parked_edges_subset : S.parked.edgeSet ⊆ H.edgeSet :=
  (edgeSet_mono S.parked_le_residual).trans S.residual_edges_subset

open Classical in
lemma low_degree_lt (v : V) : S.low.degree v < degreeScale q ^ 2 := by
  have hT : 0 < degreeScale q ^ 2 := by
    have := degreeScale_pos q
    positivity
  have hd := HighDegreeParking.low_degree_lt S.residual (degreeScale q ^ 2) hT v
  simpa only [low, degree, neighborFinset, ← Set.ncard_eq_toFinset_card', pow_two] using hd

open Classical in
lemma low_card_le : S.low.edgeFinset.card ≤ Fintype.card H.verts * degreeScale q :=
  (Finset.card_le_card (edgeFinset_mono S.low_le_residual)).trans S.residual_card_le

open Classical in
lemma parked_card_le : S.parked.edgeFinset.card ≤ Fintype.card H.verts * degreeScale q :=
  (Finset.card_le_card (edgeFinset_mono S.parked_le_residual)).trans S.residual_card_le

open Classical in
lemma low_sup_parked : S.low ⊔ S.parked = S.residual :=
  HighDegreeParking.low_sup_parked S.residual _

open Classical in
lemma low_disjoint_parked : Disjoint S.low.edgeSet S.parked.edgeSet :=
  HighDegreeParking.disjoint_edgeSets S.residual _

open Classical in
lemma paid_disjoint_residual {A : G.Subgraph} (hA : A ∈ S.paid) :
    Disjoint A.edgeSet S.residual.edgeSet := by
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hA
  exact CFSApproximation.local_disjoint S.packing hJ

open Classical in
lemma paid_disjoint_low {A : G.Subgraph} (hA : A ∈ S.paid) :
    Disjoint A.edgeSet S.low.edgeSet :=
  (S.paid_disjoint_residual hA).mono_right (edgeSet_mono S.low_le_residual)

open Classical in
lemma paid_disjoint_parked {A : G.Subgraph} (hA : A ∈ S.paid) :
    Disjoint A.edgeSet S.parked.edgeSet :=
  (S.paid_disjoint_residual hA).mono_right (edgeSet_mono S.parked_le_residual)

open Classical in
/-- Exact local original-edge conservation before parking. -/
lemma cover_residual : (⋃ A ∈ S.paid, A.edgeSet) ∪ S.residual.edgeSet = H.edgeSet := by
  have hp : (⋃ A ∈ S.paid, A.edgeSet) =
      ⋃ J ∈ S.packing.pieces, (Subgraph.coeSubgraph J).edgeSet := by
    ext e
    simp only [paid, Set.mem_iUnion, Finset.mem_image, exists_prop]
    constructor
    · rintro ⟨A, ⟨J, hJ, rfl⟩, he⟩
      exact ⟨J, hJ, he⟩
    · rintro ⟨J, hJ, he⟩
      exact ⟨Subgraph.coeSubgraph J, ⟨J, hJ, rfl⟩, he⟩
  rw [hp, Set.union_comm]
  exact CFSApproximation.local_cover S.packing

open Classical in
/-- Exact local original-edge conservation after concrete parking. -/
lemma cover : (⋃ A ∈ S.paid, A.edgeSet) ∪ S.low.edgeSet ∪ S.parked.edgeSet = H.edgeSet := by
  rw [Set.union_assoc, ← edgeSet_sup, S.low_sup_parked]
  exact S.cover_residual

open Classical in
/-- The residual can be passed as an actual subgraph on the ORIGINAL support. -/
def residualSubgraph : G.Subgraph := onSupport H S.residual S.residual_le

open Classical in
/-- The low graph with its original declared support for local absorption. -/
noncomputable def lowSubgraph : G.Subgraph := onSupport H S.low S.low_le

open Classical in
/-- The parked graph with its original declared support. -/
noncomputable def parkedSubgraph : G.Subgraph := onSupport H S.parked S.parked_le

open Classical in
@[simp] lemma residualSubgraph_verts : S.residualSubgraph.verts = H.verts := rfl
open Classical in
@[simp] lemma lowSubgraph_verts : S.lowSubgraph.verts = H.verts := rfl
open Classical in
@[simp] lemma parkedSubgraph_verts : S.parkedSubgraph.verts = H.verts := rfl

open Classical in
@[simp] lemma residualSubgraph_spanningCoe : S.residualSubgraph.spanningCoe = S.residual := rfl
open Classical in
@[simp] lemma lowSubgraph_spanningCoe : S.lowSubgraph.spanningCoe = S.low := rfl
open Classical in
@[simp] lemma parkedSubgraph_spanningCoe : S.parkedSubgraph.spanningCoe = S.parked := rfl

open Classical in
@[simp] lemma residualSubgraph_edgeSet : S.residualSubgraph.edgeSet = S.residual.edgeSet := rfl
open Classical in
@[simp] lemma lowSubgraph_edgeSet : S.lowSubgraph.edgeSet = S.low.edgeSet := rfl
open Classical in
@[simp] lemma parkedSubgraph_edgeSet : S.parkedSubgraph.edgeSet = S.parked.edgeSet := rfl

open Classical in
lemma residualSubgraph_le : S.residualSubgraph ≤ H := onSupport_le _ _ _
open Classical in
lemma lowSubgraph_le : S.lowSubgraph ≤ H := onSupport_le _ _ _
open Classical in
lemma parkedSubgraph_le : S.parkedSubgraph ≤ H := onSupport_le _ _ _

open Classical in
lemma residual_degree_zero {v : V} (hv : v ∉ H.verts) : S.residual.degree v = 0 :=
  onSupport_degree_zero H S.residual S.residual_le hv

open Classical in
lemma low_degree_zero {v : V} (hv : v ∉ H.verts) : S.low.degree v = 0 :=
  onSupport_degree_zero H S.low S.low_le hv

open Classical in
lemma parked_degree_zero {v : V} (hv : v ∉ H.verts) : S.parked.degree v = 0 :=
  onSupport_degree_zero H S.parked S.parked_le hv

open Classical in
lemma residual_support_subset : S.residual.support ⊆ H.verts := by
  intro v hv
  by_contra hn
  exact ((S.residual.degree_eq_zero_iff_notMem_support v).mp (S.residual_degree_zero hn)) hv

open Classical in
lemma low_support_subset : S.low.support ⊆ H.verts := by
  intro v hv
  by_contra hn
  exact ((S.low.degree_eq_zero_iff_notMem_support v).mp (S.low_degree_zero hn)) hv

open Classical in
lemma parked_support_subset : S.parked.support ⊆ H.verts := by
  intro v hv
  by_contra hn
  exact ((S.parked.degree_eq_zero_iff_notMem_support v).mp (S.parked_degree_zero hn)) hv

open Classical in
lemma lowSubgraph_degree_lt (v : S.lowSubgraph.verts) :
    S.lowSubgraph.coe.degree v < degreeScale q ^ 2 := by
  have he := onSupport_coe_degree H S.low S.low_le v
  have hd := S.low_degree_lt v.val
  simp only [degree, neighborFinset, ← Set.ncard_eq_toFinset_card'] at he hd ⊢
  exact he.trans_lt hd

open Classical in
lemma low_maxDegree_lt : S.low.maxDegree < degreeScale q ^ 2 := by
  cases isEmpty_or_nonempty V
  · simp only [SimpleGraph.maxDegree_of_subsingleton]
    have := degreeScale_pos q
    positivity
  · obtain ⟨v, hv⟩ := S.low.exists_maximal_degree_vertex
    rw [hv]
    exact S.low_degree_lt v

open Classical in
lemma lowSubgraph_maxDegree_lt : S.lowSubgraph.coe.maxDegree < degreeScale q ^ 2 := by
  cases isEmpty_or_nonempty S.lowSubgraph.verts
  · simp only [SimpleGraph.maxDegree_of_subsingleton]
    have := degreeScale_pos q
    positivity
  · obtain ⟨v, hv⟩ := S.lowSubgraph.coe.exists_maximal_degree_vertex
    rw [hv]
    simpa only [degree, neighborFinset, ← Set.ncard_eq_toFinset_card'] using
      S.lowSubgraph_degree_lt v

open Classical in
lemma lowSubgraph_card_le : S.lowSubgraph.coe.edgeFinset.card ≤
    Fintype.card H.verts * degreeScale q := by
  rw [CFSApproximation.coe_edgeFinset_card, S.lowSubgraph_edgeSet,
    CFSApproximation.edgeSet_ncard]
  exact S.low_card_le

open Classical in
/-- Any original-bin support condition immediately transfers to a paid piece. -/
lemma paid_verts_subset_of_subset {A : G.Subgraph} (hA : A ∈ S.paid)
    {W : Set V} (hH : H.verts ⊆ W) : A.verts ⊆ W := (S.paid_verts_subset hA).trans hH

open Classical in
/-- Finite physical-edge version of the local ledger, directly compatible with
`GlobalDecomposition26`. -/
lemma footprint_cover :
    GlobalDecomposition26.footprint S.paid ∪ S.low.edgeFinset ∪ S.parked.edgeFinset =
      GlobalDecomposition26.edges H := by
  apply Finset.coe_injective
  simpa only [Finset.coe_union, GlobalDecomposition26.coe_footprint,
    coe_edgeFinset, GlobalDecomposition26.coe_edges] using S.cover

open Classical in
lemma footprint_subset :
    (GlobalDecomposition26.footprint S.paid : Set (Sym2 V)) ⊆ H.edgeSet := by
  intro e he
  obtain ⟨A, hA, heA⟩ := (GlobalDecomposition26.mem_footprint S.paid e).mp he
  exact S.paid_edges_subset hA heA

open Classical in
lemma footprint_disjoint_residual :
    Disjoint (GlobalDecomposition26.footprint S.paid) S.residual.edgeFinset := by
  apply Finset.disjoint_left.mpr
  intro e he heR
  obtain ⟨A, hA, heA⟩ := (GlobalDecomposition26.mem_footprint S.paid e).mp he
  exact Set.disjoint_left.mp (S.paid_disjoint_residual hA) heA (mem_edgeFinset.mp heR)

open Classical in
lemma footprint_disjoint_low :
    Disjoint (GlobalDecomposition26.footprint S.paid) S.low.edgeFinset :=
  S.footprint_disjoint_residual.mono_right (edgeFinset_mono S.low_le_residual)

open Classical in
lemma footprint_disjoint_parked :
    Disjoint (GlobalDecomposition26.footprint S.paid) S.parked.edgeFinset :=
  S.footprint_disjoint_residual.mono_right (edgeFinset_mono S.parked_le_residual)

open Classical in
lemma low_disjoint_parked_finset : Disjoint S.low.edgeFinset S.parked.edgeFinset := by
  apply Finset.disjoint_coe.mp
  simpa only [coe_edgeFinset] using S.low_disjoint_parked

end Stage

end ComparablePreprocessing

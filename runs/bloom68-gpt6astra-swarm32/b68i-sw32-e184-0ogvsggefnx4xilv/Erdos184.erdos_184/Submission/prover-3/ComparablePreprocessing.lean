import Submission.ComparablePreprocessingSingle

/-!
# Comparable preprocessing of an arbitrary finite edge-disjoint bucket

`preprocess` actually runs the single-support CFS construction in every member.
The bucket need not cover the ambient graph.  Supports may overlap.  All paid,
low and parked edges are original edges, and the parked union has one genuine
orientation with a linear bound for its actual quartic bit-length profile.
-/

open scoped BigOperators

namespace ComparablePreprocessing

open SimpleGraph
open DegreeGapProfile (degreeScale)

universe u v

variable {V : Type u} [Fintype V] {I : Type v} {G : SimpleGraph V}

open Classical in
/-- Actual local stages together with the original edge-disjointness invariant. -/
structure Batch (H : I → G.Subgraph) (q : I → ℕ) (K : ℝ) where
  stage : ∀ j, Stage (H j) (q j) K
  input_pairwise : Pairwise (fun i j => Disjoint (H i).edgeSet (H j).edgeSet)

open Classical in
/-- Construct all actual CFS stages.  In particular, no local packing,
residual, paid family, or orientation is supplied as an unproved hypothesis. -/
noncomputable def preprocess {K : ℝ}
    (happrox : CFSApproximation.OrderApproximation.{u} K ((1 : ℝ) / 10))
    (hK : 0 ≤ K) (H : I → G.Subgraph) (q : I → ℕ)
    (hq : ∀ j, 8 ≤ q j)
    (hmax : ∀ j, ((H j).coe.maxDegree : ℝ) ≤
      (degreeScale (q j + 10) : ℝ) ^ (32 : ℕ))
    (hdisj : Pairwise (fun i j => Disjoint (H i).edgeSet (H j).edgeSet)) : Batch H q K where
  stage := fun j => ComparablePreprocessing.stage happrox hK (H j) (hq j) (hmax j)
  input_pairwise := hdisj

open Classical in
/-- Natural-valued maximum-degree version of the concrete constructor. -/
noncomputable def preprocessNat {K : ℝ}
    (happrox : CFSApproximation.OrderApproximation.{u} K ((1 : ℝ) / 10))
    (hK : 0 ≤ K) (H : I → G.Subgraph) (q : I → ℕ)
    (hq : ∀ j, 8 ≤ q j)
    (hmax : ∀ j, (H j).coe.maxDegree ≤ degreeScale (q j + 10) ^ (32 : ℕ))
    (hdisj : Pairwise (fun i j => Disjoint (H i).edgeSet (H j).edgeSet)) : Batch H q K :=
  preprocess happrox hK H q hq (fun j => by exact_mod_cast hmax j) hdisj

open Classical in
/-- A caller with a finite index set may use its subtype without assuming the
whole indexing type is finite. -/
noncomputable def preprocessFinset {K : ℝ}
    (happrox : CFSApproximation.OrderApproximation.{u} K ((1 : ℝ) / 10))
    (hK : 0 ≤ K) (js : Finset I) (H : I → G.Subgraph) (q : I → ℕ)
    (hq : ∀ j ∈ js, 8 ≤ q j)
    (hmax : ∀ j ∈ js, (H j).coe.maxDegree ≤ degreeScale (q j + 10) ^ (32 : ℕ))
    (hdisj : Set.PairwiseDisjoint (js : Set I) (fun j => (H j).edgeSet)) :
    Batch (fun j : js => H j) (fun j : js => q j) K :=
  preprocessNat happrox hK (fun j : js => H j) (fun j : js => q j)
    (fun j => hq j j.property) (fun j => hmax j j.property)
    (fun i j hij => hdisj i.property j.property (fun he => hij (Subtype.ext he)))

namespace Batch

variable {H : I → G.Subgraph} {q : I → ℕ} {K : ℝ} (B : Batch H q K)

open Classical in
noncomputable def paid (j : I) : Finset G.Subgraph := (B.stage j).paid

open Classical in
def residual (j : I) : SimpleGraph V := (B.stage j).residual

open Classical in
noncomputable def low (j : I) : SimpleGraph V := (B.stage j).low

open Classical in
noncomputable def parkedAt (j : I) : SimpleGraph V := (B.stage j).parked

open Classical in
lemma paid_good (j : I) {A : G.Subgraph} (hA : A ∈ B.paid j) : RawGood A :=
  (B.stage j).paid_good hA

open Classical in
lemma residual_pairwise : Pairwise (fun i j =>
    Disjoint (B.residual i).edgeSet (B.residual j).edgeSet) := by
  intro i j hij
  exact (B.input_pairwise hij).mono (B.stage i).residual_edges_subset
    (B.stage j).residual_edges_subset

open Classical in
lemma low_pairwise : Pairwise (fun i j => Disjoint (B.low i).edgeSet (B.low j).edgeSet) := by
  intro i j hij
  exact (B.input_pairwise hij).mono (B.stage i).low_edges_subset (B.stage j).low_edges_subset

open Classical in
lemma parkedAt_pairwise : Pairwise (fun i j =>
    Disjoint (B.parkedAt i).edgeSet (B.parkedAt j).edgeSet) := by
  intro i j hij
  exact (B.input_pairwise hij).mono (B.stage i).parked_edges_subset (B.stage j).parked_edges_subset

open Classical in
lemma paid_cross {i j : I} (hij : i ≠ j) {A C : G.Subgraph}
    (hA : A ∈ B.paid i) (hC : C ∈ B.paid j) : Disjoint A.edgeSet C.edgeSet :=
  (B.input_pairwise hij).mono ((B.stage i).paid_edges_subset hA)
    ((B.stage j).paid_edges_subset hC)

open Classical in
/-- A paid piece is disjoint from every residual, including its own. -/
lemma paid_disjoint_residual (i j : I) {A : G.Subgraph} (hA : A ∈ B.paid i) :
    Disjoint A.edgeSet (B.residual j).edgeSet := by
  by_cases hij : i = j
  · subst j
    exact (B.stage i).paid_disjoint_residual hA
  · exact (B.input_pairwise hij).mono ((B.stage i).paid_edges_subset hA)
      (B.stage j).residual_edges_subset

open Classical in
lemma paid_disjoint_low (i j : I) {A : G.Subgraph} (hA : A ∈ B.paid i) :
    Disjoint A.edgeSet (B.low j).edgeSet :=
  (B.paid_disjoint_residual i j hA).mono_right (edgeSet_mono (B.stage j).low_le_residual)

open Classical in
lemma paid_disjoint_parkedAt (i j : I) {A : G.Subgraph} (hA : A ∈ B.paid i) :
    Disjoint A.edgeSet (B.parkedAt j).edgeSet :=
  (B.paid_disjoint_residual i j hA).mono_right (edgeSet_mono (B.stage j).parked_le_residual)

open Classical in
lemma low_disjoint_parkedAt (i j : I) :
    Disjoint (B.low i).edgeSet (B.parkedAt j).edgeSet := by
  by_cases hij : i = j
  · subst j
    exact (B.stage i).low_disjoint_parked
  · exact (B.input_pairwise hij).mono (B.stage i).low_edges_subset
      (B.stage j).parked_edges_subset

open Classical in
lemma footprints_pairwise : Pairwise (fun i j => Disjoint
    (GlobalDecomposition26.footprint (B.paid i))
    (GlobalDecomposition26.footprint (B.paid j))) := by
  intro i j hij
  apply Finset.disjoint_coe.mp
  exact (B.input_pairwise hij).mono (B.stage i).footprint_subset (B.stage j).footprint_subset

end Batch

section Finite

variable [Fintype I]

open Classical in
/-- The real-valued total size of the ORIGINAL declared vertex supports. -/
noncomputable def supportMass (H : I → G.Subgraph) : ℝ :=
  ∑ j, (Fintype.card (H j).verts : ℝ)

open Classical in
lemma supportMass_nonneg (H : I → G.Subgraph) : 0 ≤ supportMass H := by
  exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

open Classical in
lemma supportMass_eq_cast (H : I → G.Subgraph) :
    supportMass H = ((∑ j, Fintype.card (H j).verts : ℕ) : ℝ) := by
  simp only [supportMass, Nat.cast_sum]

namespace Batch

variable {H : I → G.Subgraph} {q : I → ℕ} {K : ℝ} (B : Batch H q K)

open Classical in
/-- All paid pieces, as actual subgraphs of the original ambient graph. -/
noncomputable def paidUnion : Finset G.Subgraph := Finset.univ.biUnion B.paid

open Classical in
/-- Only the comparable input bucket, not necessarily the whole ambient graph. -/
def inputUnion (_B : Batch H q K) : SimpleGraph V := ⨆ j, (H j).spanningCoe

open Classical in
/-- The union of the graphs remaining for comparable absorption. -/
noncomputable def lowUnion : SimpleGraph V := ⨆ j, B.low j

open Classical in
/-- ONE actual parked graph, with no copied edges or vertices. -/
noncomputable def parked : SimpleGraph V :=
  HighDegreeParking.batchGraph Finset.univ B.residual (fun j => degreeScale (q j) ^ 2)

open Classical in
/-- The union of the concrete high-endpoint arcs of the local residuals. -/
noncomputable def arc (u v : V) : Prop :=
  ∃ j, HighDegreeParking.arc (B.residual j) (degreeScale (q j) ^ 2) u v

open Classical in
/-- Actual outgoing-neighbor sets, not a packet-size upper-bound surrogate. -/
noncomputable def outNeighbors (v : V) : Finset V :=
  HighDegreeParking.batchNeighbors Finset.univ B.residual
    (fun j => degreeScale (q j) ^ 2) v

open Classical in
noncomputable def outdegree (v : V) : ℕ := (B.outNeighbors v).card

open Classical in
@[simp] lemma mem_outNeighbors (u v : V) : v ∈ B.outNeighbors u ↔ B.arc u v := by
  simp only [outNeighbors, HighDegreeParking.mem_batchNeighbors, Finset.mem_univ,
    true_and, arc]

open Classical in
lemma parked_adj_iff_neighbors (u v : V) :
    B.parked.Adj u v ↔ v ∈ B.outNeighbors u ∨ u ∈ B.outNeighbors v :=
  HighDegreeParking.batch_adj_iff Finset.univ B.residual _ u v

open Classical in
lemma parked_adj_iff_arc (u v : V) : B.parked.Adj u v ↔ B.arc u v ∨ B.arc v u := by
  rw [B.parked_adj_iff_neighbors, B.mem_outNeighbors, B.mem_outNeighbors]

open Classical in
/-- Edge-disjoint INPUTS prove genuine asymmetry of the union orientation. -/
lemma neighbors_asymm {u v : V} (h : v ∈ B.outNeighbors u) : u ∉ B.outNeighbors v := by
  apply HighDegreeParking.batch_asymm Finset.univ B.residual
    (fun j => degreeScale (q j) ^ 2) (fun i _ j _ hij => B.residual_pairwise hij) h

open Classical in
lemma arc_asymm {u v : V} (h : B.arc u v) : ¬ B.arc v u := by
  simpa only [← B.mem_outNeighbors] using
    B.neighbors_asymm ((B.mem_outNeighbors u v).mpr h)

open Classical in
/-- Finset and relation orientation views are both exposed for the final OP call. -/
lemma orientation (u v : V) :
    (B.parked.Adj u v ↔ B.arc u v ∨ B.arc v u) ∧ (B.arc u v → ¬ B.arc v u) :=
  ⟨B.parked_adj_iff_arc u v, B.arc_asymm⟩

open Classical in
lemma paidUnion_good {A : G.Subgraph} (hA : A ∈ B.paidUnion) : RawGood A := by
  obtain ⟨j, _, hA⟩ := Finset.mem_biUnion.mp hA
  exact B.paid_good j hA

open Classical in
lemma paidUnion_globalGood {A : G.Subgraph} (hA : A ∈ B.paidUnion) :
    GlobalDecomposition26.Good A.coe :=
  (rawGood_iff_globalGood A).mp (B.paidUnion_good hA)

open Classical in
lemma paidUnion_pairwise :
    Set.PairwiseDisjoint (B.paidUnion : Set G.Subgraph) Subgraph.edgeSet := by
  apply GlobalDecomposition26.pairwise_biUnion
  · intro j _
    exact (B.stage j).paid_pairwise
  · intro i _ j _ hij
    exact B.footprints_pairwise hij

open Classical in
/-- The actual total number of local paid pieces, not merely their deduplicated union. -/
lemma paid_total_le : (∑ j, ((B.paid j).card : ℝ)) ≤
    100 * (1 + 2 * K) * supportMass H := by
  calc
    _ ≤ ∑ j, 100 * (1 + 2 * K) * (Fintype.card (H j).verts : ℝ) :=
      Finset.sum_le_sum (fun j _ => (B.stage j).paid_card_le)
    _ = _ := by rw [supportMass, Finset.mul_sum]

open Classical in
/-- Good pieces have edges, so edge-disjoint buckets cannot identify a paid piece. -/
lemma paidUnion_card_eq : B.paidUnion.card = ∑ j, (B.paid j).card := by
  apply GlobalDecomposition26.biUnion_card_eq_of_good
  · intro i _ j _ hij
    exact B.footprints_pairwise hij
  · intro j _ A hA
    exact (B.stage j).paid_globalGood hA

open Classical in
lemma paidUnion_card_le : (B.paidUnion.card : ℝ) ≤
    100 * (1 + 2 * K) * supportMass H := by
  rw [B.paidUnion_card_eq, Nat.cast_sum]
  exact B.paid_total_le

open Classical in
/-- Generic declared-support budget, before specializing to multiplicity six. -/
lemma paid_total_le_of_supportMass_le (hK : 0 ≤ K) {b : ℝ}
    (hb : supportMass H ≤ b) :
    (∑ j, ((B.paid j).card : ℝ)) ≤ 100 * (1 + 2 * K) * b :=
  B.paid_total_le.trans (mul_le_mul_of_nonneg_left hb (by positivity))

open Classical in
lemma paidUnion_card_le_of_supportMass_le (hK : 0 ≤ K) {b : ℝ}
    (hb : supportMass H ≤ b) : (B.paidUnion.card : ℝ) ≤ 100 * (1 + 2 * K) * b :=
  B.paidUnion_card_le.trans (mul_le_mul_of_nonneg_left hb (by positivity))

omit [Fintype I] in
open Classical in
/-- Correct handshaking mass: CFS bounds edges by `h*t`, so parking uses `a=2h`. -/
lemma residual_mass_le (j : I) :
    2 * (B.residual j).edgeFinset.card ≤ (2 * Fintype.card (H j).verts) * degreeScale (q j) :=
  (B.stage j).residual_mass_le

open Classical in
/-- The profile of the ACTUAL union outdegrees.  Small actual packets are handled
by domination by full high-degree packets, not by a false size-threshold claim. -/
lemma parked_profile_le :
    (∑ v, (Nat.size (B.outdegree v) : ℝ) ^ 4) ≤ (6561 / 4 : ℝ) * supportMass H := by
  have hp := HighDegreeParking.batch_profile_le Finset.univ B.residual q
    (fun j => 2 * Fintype.card (H j).verts) (fun j _ => B.residual_mass_le j)
  calc
    _ ≤ (6561 / 8 : ℝ) * ∑ j, ((2 * Fintype.card (H j).verts : ℕ) : ℝ) := hp
    _ = _ := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, supportMass, ← Finset.mul_sum]
      ring

open Classical in
lemma parked_profile_le_of_supportMass_le {b : ℝ} (hb : supportMass H ≤ b) :
    (∑ v, (Nat.size (B.outdegree v) : ℝ) ^ 4) ≤ (6561 / 4 : ℝ) * b :=
  B.parked_profile_le.trans (mul_le_mul_of_nonneg_left hb (by norm_num))

open Classical in
/-- The required multiplicity-six numerical constant. -/
lemma parked_profile_le_six (hb : supportMass H ≤ 6 * (Fintype.card V : ℝ)) :
    (∑ v, (Nat.size (B.outdegree v) : ℝ) ^ 4) ≤
      (19683 / 2 : ℝ) * (Fintype.card V : ℝ) := by
  have hp := B.parked_profile_le_of_supportMass_le hb
  nlinarith only [hp]

open Classical in
lemma parked_profile_le_six_nat
    (hb : (∑ j, Fintype.card (H j).verts) ≤ 6 * Fintype.card V) :
    (∑ v, (Nat.size (B.outdegree v) : ℝ) ^ 4) ≤
      (19683 / 2 : ℝ) * (Fintype.card V : ℝ) := by
  apply B.parked_profile_le_six
  rw [supportMass_eq_cast]
  exact_mod_cast hb

open Classical in
/-- Any later deletion of outgoing neighbors preserves the same single profile budget. -/
lemma profile_le_of_neighbors_subset (N : V → Finset V)
    (hN : ∀ v, N v ⊆ B.outNeighbors v) :
    (∑ v, (Nat.size ((N v).card) : ℝ) ^ 4) ≤ (6561 / 4 : ℝ) * supportMass H := by
  exact (OwnedSpokeProfile4.profile_mono Finset.univ (fun v => (N v).card) B.outdegree
    (fun v _ => Finset.card_le_card (hN v))).trans B.parked_profile_le

omit [Fintype I] in
open Classical in
lemma inputUnion_edges : B.inputUnion.edgeSet = ⋃ j, (H j).edgeSet := by
  simp only [inputUnion, edgeSet_iSup, Subgraph.edgeSet_spanningCoe]

omit [Fintype I] in
open Classical in
lemma lowUnion_edges : B.lowUnion.edgeSet = ⋃ j, (B.low j).edgeSet :=
  edgeSet_iSup

open Classical in
lemma parked_edges : B.parked.edgeSet = ⋃ j, (B.parkedAt j).edgeSet := by
  simp only [parked, HighDegreeParking.batchGraph, Finset.sup_eq_iSup, edgeSet_iSup,
    Finset.mem_univ, iSup_pos]
  rfl

omit [Fintype I] in
open Classical in
lemma inputUnion_le : B.inputUnion ≤ G := iSup_le fun j => (H j).spanningCoe_le

omit [Fintype I] in
open Classical in
lemma lowUnion_le_input : B.lowUnion ≤ B.inputUnion := by
  apply iSup_le
  intro j
  exact (B.stage j).low_le.trans (le_iSup (fun j => (H j).spanningCoe) j)

open Classical in
lemma parked_le_input : B.parked ≤ B.inputUnion := by
  intro u v huv
  rw [parked_adj_iff_arc] at huv
  rcases huv with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact (le_iSup (fun j => (H j).spanningCoe) j)
      ((B.stage j).residual_le (HighDegreeParking.arc_adj _ _ hj))
  · exact (le_iSup (fun j => (H j).spanningCoe) j)
      ((B.stage j).residual_le (HighDegreeParking.arc_adj _ _ hj).symm)

omit [Fintype I] in
open Classical in
lemma lowUnion_le : B.lowUnion ≤ G := B.lowUnion_le_input.trans B.inputUnion_le

open Classical in
lemma parked_le : B.parked ≤ G := B.parked_le_input.trans B.inputUnion_le

open Classical in
lemma paidUnion_edges : (⋃ A ∈ B.paidUnion, A.edgeSet) =
    ⋃ j, ⋃ A ∈ B.paid j, A.edgeSet := by
  ext e
  simp only [paidUnion, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_univ,
    true_and, exists_prop]
  constructor
  · rintro ⟨A, ⟨j, hA⟩, he⟩
    exact ⟨j, A, hA, he⟩
  · rintro ⟨j, A, hA, he⟩
    exact ⟨A, ⟨j, hA⟩, he⟩

open Classical in
/-- Exact ORIGINAL edge ledger for the comparable bucket, with no covering
assumption on the ambient graph and no introduction of reserved edges. -/
lemma cover : (⋃ A ∈ B.paidUnion, A.edgeSet) ∪ B.lowUnion.edgeSet ∪ B.parked.edgeSet =
    ⋃ j, (H j).edgeSet := by
  rw [B.paidUnion_edges, B.lowUnion_edges, B.parked_edges]
  ext e
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ((⟨j, A, hA, he⟩ | ⟨j, he⟩) | ⟨j, he⟩)
    · exact ⟨j, (B.stage j).paid_edges_subset hA he⟩
    · exact ⟨j, (B.stage j).low_edges_subset he⟩
    · exact ⟨j, (B.stage j).parked_edges_subset he⟩
  · rintro ⟨j, he⟩
    rw [← (B.stage j).cover] at he
    rcases he with (he | he) | he
    · obtain ⟨A, hA, he⟩ := Set.mem_iUnion₂.mp he
      exact Or.inl (Or.inl ⟨j, A, hA, he⟩)
    · exact Or.inl (Or.inr ⟨j, he⟩)
    · exact Or.inr ⟨j, he⟩

open Classical in
lemma paidUnion_disjoint_lowUnion :
    Disjoint (⋃ A ∈ B.paidUnion, A.edgeSet) B.lowUnion.edgeSet := by
  rw [B.paidUnion_edges, B.lowUnion_edges]
  apply Set.disjoint_left.mpr
  intro e heP heL
  obtain ⟨i, A, hA, heA⟩ := by simpa only [Set.mem_iUnion, exists_prop] using heP
  obtain ⟨j, heJ⟩ := Set.mem_iUnion.mp heL
  exact Set.disjoint_left.mp (B.paid_disjoint_low i j hA) heA heJ

open Classical in
lemma paidUnion_disjoint_parked :
    Disjoint (⋃ A ∈ B.paidUnion, A.edgeSet) B.parked.edgeSet := by
  rw [B.paidUnion_edges, B.parked_edges]
  apply Set.disjoint_left.mpr
  intro e heP heY
  obtain ⟨i, A, hA, heA⟩ := by simpa only [Set.mem_iUnion, exists_prop] using heP
  obtain ⟨j, heJ⟩ := Set.mem_iUnion.mp heY
  exact Set.disjoint_left.mp (B.paid_disjoint_parkedAt i j hA) heA heJ

open Classical in
lemma lowUnion_disjoint_parked : Disjoint B.lowUnion.edgeSet B.parked.edgeSet := by
  rw [B.lowUnion_edges, B.parked_edges]
  apply Set.disjoint_left.mpr
  intro e heL heY
  obtain ⟨i, heI⟩ := Set.mem_iUnion.mp heL
  obtain ⟨j, heJ⟩ := Set.mem_iUnion.mp heY
  exact Set.disjoint_left.mp (B.low_disjoint_parkedAt i j) heI heJ

open Classical in
/-- Native finite original-edge ledger for final assembly. -/
lemma footprint_cover :
    GlobalDecomposition26.footprint B.paidUnion ∪ B.lowUnion.edgeFinset ∪ B.parked.edgeFinset =
      B.inputUnion.edgeFinset := by
  apply Finset.coe_injective
  simpa only [Finset.coe_union, GlobalDecomposition26.coe_footprint, coe_edgeFinset,
    B.inputUnion_edges] using B.cover

open Classical in
lemma inputUnion_edgeFinset : B.inputUnion.edgeFinset =
    Finset.univ.biUnion (fun j => GlobalDecomposition26.edges (H j)) := by
  ext e
  simp only [mem_edgeFinset, B.inputUnion_edges, Set.mem_iUnion, Finset.mem_biUnion,
    Finset.mem_univ, true_and, GlobalDecomposition26.mem_edges]

open Classical in
lemma footprint_disjoint_lowUnion :
    Disjoint (GlobalDecomposition26.footprint B.paidUnion) B.lowUnion.edgeFinset := by
  apply Finset.disjoint_coe.mp
  simpa only [GlobalDecomposition26.coe_footprint, coe_edgeFinset] using
    B.paidUnion_disjoint_lowUnion

open Classical in
lemma footprint_disjoint_parked :
    Disjoint (GlobalDecomposition26.footprint B.paidUnion) B.parked.edgeFinset := by
  apply Finset.disjoint_coe.mp
  simpa only [GlobalDecomposition26.coe_footprint, coe_edgeFinset] using
    B.paidUnion_disjoint_parked

open Classical in
lemma lowUnion_disjoint_parked_finset : Disjoint B.lowUnion.edgeFinset B.parked.edgeFinset := by
  apply Finset.disjoint_coe.mp
  simpa only [coe_edgeFinset] using B.lowUnion_disjoint_parked

open Classical in
/-- Every paid member belongs to an ORIGINAL support, not a spanning copy. -/
lemma paidUnion_le_some {A : G.Subgraph} (hA : A ∈ B.paidUnion) : ∃ j, A ≤ H j := by
  obtain ⟨j, _, hA⟩ := Finset.mem_biUnion.mp hA
  exact ⟨j, (B.stage j).paid_le hA⟩

open Classical in
lemma paidUnion_verts_subset_some {A : G.Subgraph} (hA : A ∈ B.paidUnion) :
    ∃ j, A.verts ⊆ (H j).verts := by
  obtain ⟨j, hj⟩ := B.paidUnion_le_some hA
  exact ⟨j, hj.1⟩

open Classical in
lemma paidUnion_edges_subset_input :
    (⋃ A ∈ B.paidUnion, A.edgeSet) ⊆ B.inputUnion.edgeSet := by
  intro e he
  obtain ⟨A, hA, heA⟩ := Set.mem_iUnion₂.mp he
  obtain ⟨j, hj⟩ := B.paidUnion_le_some hA
  rw [B.inputUnion_edges]
  exact Set.mem_iUnion.mpr ⟨j, Subgraph.edgeSet_mono hj heA⟩

open Classical in
/-- Exclusion of ANY reserved edge set is inherited from the input bucket. -/
lemma disjoint_reserved (E : Set (Sym2 V))
    (hE : ∀ j, Disjoint (H j).edgeSet E) :
    Disjoint (⋃ A ∈ B.paidUnion, A.edgeSet) E ∧
      Disjoint B.lowUnion.edgeSet E ∧ Disjoint B.parked.edgeSet E := by
  have hd : Disjoint B.inputUnion.edgeSet E := by
    rw [B.inputUnion_edges]
    apply Set.disjoint_left.mpr
    intro e he heE
    obtain ⟨j, heJ⟩ := Set.mem_iUnion.mp he
    exact Set.disjoint_left.mp (hE j) heJ heE
  exact ⟨hd.mono_left B.paidUnion_edges_subset_input,
    hd.mono_left (edgeSet_mono B.lowUnion_le_input),
    hd.mono_left (edgeSet_mono B.parked_le_input)⟩

open Classical in
lemma lowUnion_edgeFinset : B.lowUnion.edgeFinset =
    Finset.univ.biUnion (fun j => (B.low j).edgeFinset) := by
  ext e
  simp only [mem_edgeFinset, B.lowUnion_edges, Set.mem_iUnion, Finset.mem_biUnion,
    Finset.mem_univ, true_and]

open Classical in
lemma lowUnion_card_le : B.lowUnion.edgeFinset.card ≤
    ∑ j, Fintype.card (H j).verts * degreeScale (q j) := by
  calc
    _ ≤ ∑ j, (B.low j).edgeFinset.card := by
      rw [B.lowUnion_edgeFinset]
      exact Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum (fun j _ => (B.stage j).low_card_le)

open Classical in
/-- Independent numerical conservation of all original edges in this bucket. -/
lemma edge_card_conservation :
    (GlobalDecomposition26.footprint B.paidUnion).card +
      B.lowUnion.edgeFinset.card + B.parked.edgeFinset.card = B.inputUnion.edgeFinset.card := by
  have hd : Disjoint (GlobalDecomposition26.footprint B.paidUnion ∪ B.lowUnion.edgeFinset)
      B.parked.edgeFinset :=
    Finset.disjoint_union_left.mpr ⟨B.footprint_disjoint_parked, B.lowUnion_disjoint_parked_finset⟩
  rw [← B.footprint_cover, Finset.card_union_of_disjoint hd,
    Finset.card_union_of_disjoint B.footprint_disjoint_lowUnion]

end Batch

open Classical in
/-- A direct bounded existence theorem.  The returned batch retains all of the
local support, strict-degree, orientation, and exact-ledger APIs above. -/
theorem exists_preprocessing_bounded {K b : ℝ}
    (happrox : CFSApproximation.OrderApproximation.{u} K ((1 : ℝ) / 10))
    (hK : 0 ≤ K) (H : I → G.Subgraph) (q : I → ℕ)
    (hq : ∀ j, 8 ≤ q j)
    (hmax : ∀ j, (H j).coe.maxDegree ≤ degreeScale (q j + 10) ^ (32 : ℕ))
    (hdisj : Pairwise (fun i j => Disjoint (H i).edgeSet (H j).edgeSet))
    (hb : supportMass H ≤ b) :
    ∃ B : Batch H q K,
      (∑ j, ((B.paid j).card : ℝ)) ≤ 100 * (1 + 2 * K) * b ∧
      (∑ v, (Nat.size (B.outdegree v) : ℝ) ^ 4) ≤ (6561 / 4 : ℝ) * b := by
  let B := preprocessNat happrox hK H q hq hmax hdisj
  exact ⟨B, B.paid_total_le_of_supportMass_le hK hb, B.parked_profile_le_of_supportMass_le hb⟩

open Classical in
/-- Multiplicity-six specialization, with exactly the requested profile constant. -/
theorem exists_preprocessing_six {K : ℝ}
    (happrox : CFSApproximation.OrderApproximation.{u} K ((1 : ℝ) / 10))
    (hK : 0 ≤ K) (H : I → G.Subgraph) (q : I → ℕ)
    (hq : ∀ j, 8 ≤ q j)
    (hmax : ∀ j, (H j).coe.maxDegree ≤ degreeScale (q j + 10) ^ (32 : ℕ))
    (hdisj : Pairwise (fun i j => Disjoint (H i).edgeSet (H j).edgeSet))
    (hb : (∑ j, Fintype.card (H j).verts) ≤ 6 * Fintype.card V) :
    ∃ B : Batch H q K,
      (∑ j, ((B.paid j).card : ℝ)) ≤ 600 * (1 + 2 * K) * (Fintype.card V : ℝ) ∧
      (∑ v, (Nat.size (B.outdegree v) : ℝ) ^ 4) ≤
        (19683 / 2 : ℝ) * (Fintype.card V : ℝ) := by
  let B := preprocessNat happrox hK H q hq hmax hdisj
  refine ⟨B, ?_, B.parked_profile_le_six_nat hb⟩
  have hm : supportMass H ≤ 6 * (Fintype.card V : ℝ) := by
    rw [supportMass_eq_cast]
    exact_mod_cast hb
  calc
    _ ≤ 100 * (1 + 2 * K) * (6 * (Fintype.card V : ℝ)) :=
      B.paid_total_le_of_supportMass_le hK hm
    _ = _ := by ring

end Finite

end ComparablePreprocessing

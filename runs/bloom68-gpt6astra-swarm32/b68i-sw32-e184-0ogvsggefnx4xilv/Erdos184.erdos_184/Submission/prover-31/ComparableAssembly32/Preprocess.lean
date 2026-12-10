import Submission.ComparableAssembly32.Phases
import Submission.OwnedComparable2
import Submission.ComparablePreprocessing

/-!
# Actual comparable preprocessing for the owned-bank phase family

The inputs to CFS are the canonical minimum-original-rank pieces on their six-bin
windows.  The graphs passed to the phase scheduler are exactly the low graphs of
`ComparablePreprocessing`, extended by bottom off the selected finite index set.
Only endpoints of eligible edges must be nonbad: retained window isolates need
not be nonbad.  No packing, local decomposition, or desired `Family` is assumed
by the concrete constructor.  The order-approximation input remains explicit.
-/

set_option linter.style.openClassical false
set_option autoImplicit false
open scoped BigOperators Classical
noncomputable section

namespace ComparableAssembly32.Preprocess

open OwnedSpokeScales

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The existing preprocessing scale has exponent offset two. -/
theorem degreeScale_threshold (j : ℕ) :
    DegreeGapProfile.degreeScale (j + 8) = threshold j :=
  HighDegreeParking.degreeScale_shift_eight j

/-- The actual maximum-degree input scale is the original canonical bin bound. -/
theorem degreeScale_degreeBound (j : ℕ) :
    DegreeGapProfile.degreeScale ((j + 8) + 10) = degreeBound j := by
  simpa only [Nat.add_assoc, show (8 : ℕ) + 10 = 18 from rfl, degreeBound, exponent] using
    DegreeGapProfile4.degreeScale_shift_eighteen j

/-- This is literally prover8's batch on prover2's original-support pieces. -/
abbrev Batch (G B : SimpleGraph V) (hBG : B ≤ G) (J : Finset ℕ) (K : ℝ) :=
  ComparablePreprocessing.Batch
    (fun j : J => OwnedComparable2.asSubgraph G B hBG j)
    (fun j : J => (j : ℕ) + 8) K

variable {B : SimpleGraph V} {hBG : B ≤ G} {J : Finset ℕ} {K : ℝ}

/-- Actual ambient low graphs, with no graph fabricated outside the finite bucket. -/
def lowFamily (P : Batch G B hBG J K) (j : ℕ) : SimpleGraph V :=
  if hj : j ∈ J then P.low ⟨j, hj⟩ else ⊥

omit [DecidableEq V] [DecidableRel G.Adj] in
@[simp] theorem lowFamily_of_mem (P : Batch G B hBG J K) {j : ℕ} (hj : j ∈ J) :
    lowFamily P j = P.low ⟨j, hj⟩ := by simp only [lowFamily, dif_pos hj]

omit [DecidableEq V] [DecidableRel G.Adj] in
@[simp] theorem lowFamily_of_notMem (P : Batch G B hBG J K) {j : ℕ} (hj : j ∉ J) :
    lowFamily P j = ⊥ := by simp only [lowFamily, dif_neg hj]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem lowFamily_le_piece (P : Batch G B hBG J K) {j : ℕ} (hj : j ∈ J) :
    lowFamily P j ≤ OwnedComparable2.H G B j := by
  rw [lowFamily_of_mem P hj]
  exact (P.stage ⟨j, hj⟩).low_le

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem lowFamily_le_eligible (P : Batch G B hBG J K) {j : ℕ} (hj : j ∈ J) :
    lowFamily P j ≤ B :=
  (lowFamily_le_piece P hj).trans (OwnedComparable2.H_le G B j)

omit [DecidableEq V] in
/-- The original canonical rank agrees with the parent's native degree instance. -/
theorem rho_eq_parent (v : V) :
    OwnedComparable2.rho G v = OwnedDegreeBins.rank (G.degree v) := by
  simp only [OwnedComparable2.rho, SimpleGraph.degree, SimpleGraph.neighborFinset,
    Set.toFinset_card, ← Nat.card_eq_fintype_card]

omit [DecidableEq V] in
/-- Normalize the original graph's degree instance without changing its rank. -/
theorem window_eq_parent (j : ℕ) :
    OwnedComparable2.W G j = OwnedDegreeBins.window (fun v => G.degree v) j := by
  simpa only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card,
    ← Nat.card_eq_fintype_card] using OwnedComparable2.W_eq_ownedWindow G j

omit [DecidableEq V] in
theorem lowFamily_support_window (P : Batch G B hBG J K) {j : ℕ} (hj : j ∈ J) :
    (lowFamily P j).support ⊆
      (OwnedDegreeBins.window (fun v => G.degree v) j : Set V) := by
  rw [← window_eq_parent]
  exact (SimpleGraph.support_mono (lowFamily_le_piece P hj)).trans
    (OwnedComparable2.H_support_subset_W G B j)

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The stronger strict bound is on the actual ambient low graph, not on original degrees. -/
theorem lowFamily_degree_lt (P : Batch G B hBG J K) {j : ℕ} (hj : j ∈ J) (v : V) :
    (lowFamily P j).degree v < threshold j ^ 2 := by
  rw [lowFamily_of_mem P hj]
  have hd := (P.stage ⟨j, hj⟩).low_degree_lt v
  rw [degreeScale_threshold] at hd
  convert! hd using 1

omit [DecidableEq V] in
theorem lowFamily_edges_le (P : Batch G B hBG J K) {j : ℕ} (hj : j ∈ J) :
    (lowFamily P j).edgeFinset.card ≤
      (OwnedDegreeBins.window (fun v => G.degree v) j).card * threshold j := by
  rw [lowFamily_of_mem P hj]
  have he := (P.stage ⟨j, hj⟩).low_card_le
  rw [degreeScale_threshold, OwnedComparable2.card_asSubgraph_verts, window_eq_parent] at he
  convert! he using 1

variable {q : ℕ} {O : OwnedOrientation23.Ownership G}

/-- Discharge every phase-family graph premise from a real preprocessing batch.
The nonbad input is edge-local; symmetry supplies the other endpoint. -/
theorem family_of_batch (R : OwnedReservoir.Reservoir q O) (P : Batch G B hBG J K)
    (hpos : ∀ j ∈ J, 0 < j)
    (hbank : Disjoint B.edgeFinset (banks R))
    (hgood : ∀ u v, B.Adj u v → u ∉ OwnedReservoir.badVertices O R.pool) :
    Family R J (lowFamily P) where
  positive := hpos
  le_original := fun _ hj => (lowFamily_le_eligible P hj).trans hBG
  pairwise := by
    intro i hi j hj hij
    rw [lowFamily_of_mem P hi, lowFamily_of_mem P hj]
    exact SimpleGraph.disjoint_edgeSet.mp
      (P.low_pairwise (fun he => hij (congrArg Subtype.val he)))
  outside_banks := fun _ hj =>
    hbank.mono_left (SimpleGraph.edgeFinset_mono (lowFamily_le_eligible P hj))
  support_window := fun _ hj => lowFamily_support_window P hj
  nonbad := by
    intro j hj v hv
    obtain ⟨w, hvw⟩ := (lowFamily P j).mem_support.mp hv
    exact hgood v w (lowFamily_le_eligible P hj hvw)
  degree_le := by
    intro j hj v
    have hd := lowFamily_degree_lt P hj v
    omega
  edges_le := fun _ hj => lowFamily_edges_le P hj

/-- All preprocessing graph/scale premises are proved using the canonical adapter. -/
def runBatch (happrox : CFSApproximation.OrderApproximation.{u} K ((1 : ℝ) / 10))
    (hK : 0 ≤ K) (G B : SimpleGraph V) (hBG : B ≤ G) (J : Finset ℕ) :
    Batch G B hBG J K :=
  ComparablePreprocessing.preprocessNat happrox hK
    (fun j : J => OwnedComparable2.asSubgraph G B hBG j)
    (fun j : J => (j : ℕ) + 8) (fun _ => by omega)
    (fun j => by
      rw [degreeScale_degreeBound]
      exact OwnedComparable2.asSubgraph_maxDegree_le G B hBG j)
    (fun i j hij => OwnedComparable2.asSubgraph_edgeSets_pairwise_disjoint G B hBG
      (fun he => hij (Subtype.ext he)))

omit [DecidableEq V] in
/-- Multiplicity six uses the actual declared CFS supports, including isolates. -/
theorem sum_input_verts_le (G B : SimpleGraph V) (hBG : B ≤ G) (J : Finset ℕ) :
    (∑ j : J, Fintype.card (OwnedComparable2.asSubgraph G B hBG j).verts) ≤
      6 * Fintype.card V := by
  simp only [OwnedComparable2.card_asSubgraph_verts]
  calc
    _ = ∑ j ∈ J, (OwnedComparable2.W G j).card := by
      convert! Finset.sum_coe_sort J (fun j => (OwnedComparable2.W G j).card) using 1
    _ ≤ _ := OwnedComparable2.sum_W_card_le G J

omit [DecidableRel G.Adj] in
/-- The scheduler's finite source ledger is exactly the batch's actual low union. -/
theorem lowUnion_edgeFinset (P : Batch G B hBG J K) :
    P.lowUnion.edgeFinset = J.biUnion (fun j => (lowFamily P j).edgeFinset) := by
  rw [P.lowUnion_edgeFinset]
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j.val, j.property, by simpa only [lowFamily_of_mem P j.property] using hj⟩
  · rintro ⟨j, hj, he⟩
    exact ⟨⟨j, hj⟩, by simpa only [lowFamily_of_mem P hj] using he⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The canonical finite cutoff covers exactly the eligible comparable bucket,
not the entire ambient graph. -/
theorem inputUnion_eq_comparable {cutoff : ℕ}
    (P : Batch G B hBG (OwnedComparable2.indices G cutoff) K)
    (hlarge : ∀ u v, B.Adj u v → cutoff ≤ OwnedComparable2.rho G u) :
    P.inputUnion = OwnedComparable2.comparable G B := by
  change (⨆ j : OwnedComparable2.indices G cutoff,
    (OwnedComparable2.asSubgraph G B hBG j).spanningCoe) = _
  simpa only [OwnedComparable2.asSubgraph_spanningCoe, iSup_subtype] using
    OwnedComparable2.iSup_H G B cutoff hlarge

/-- Typed result for the global producer. `batch` retains actual CFS pieces,
parked graph and orientation; `family` is directly consumed by the phase driver. -/
structure Output (R : OwnedReservoir.Reservoir q O) (B : SimpleGraph V) (hBG : B ≤ G)
    (cutoff : ℕ) (K : ℝ) where
  batch : Batch G B hBG (OwnedComparable2.indices G cutoff) K
  family : Family R (OwnedComparable2.indices G cutoff) (lowFamily batch)
  input_eq : batch.inputUnion = OwnedComparable2.comparable G B

namespace Output

variable {R : OwnedReservoir.Reservoir q O} {cutoff : ℕ}
variable (A : Output R B hBG cutoff K)

/-- The concrete residual source family passed to comparable absorption. -/
def F : ℕ → SimpleGraph V := lowFamily A.batch

/-- A projection with the `F` name, for direct use by the parent phase theorem. -/
theorem family_F : Family R (OwnedComparable2.indices G cutoff) A.F := A.family

@[simp] theorem F_off {j : ℕ} (hj : j ∉ OwnedComparable2.indices G cutoff) : A.F j = ⊥ :=
  lowFamily_of_notMem A.batch hj

/-- Native physical-edge ledger, using exactly the source family consumed by phases. -/
theorem footprint_cover :
    GlobalDecomposition26.footprint A.batch.paidUnion ∪
      (OwnedComparable2.indices G cutoff).biUnion (fun j => (A.F j).edgeFinset) ∪
      A.batch.parked.edgeFinset = (OwnedComparable2.comparable G B).edgeFinset := by
  unfold F
  rw [← lowUnion_edgeFinset A.batch, ← A.input_eq]
  apply Finset.coe_injective
  simpa only [Finset.coe_union, SimpleGraph.coe_edgeFinset] using
    congrArg (fun E : Finset (Sym2 V) => (E : Set (Sym2 V))) A.batch.footprint_cover

theorem paid_disjoint_sources :
    Disjoint (GlobalDecomposition26.footprint A.batch.paidUnion)
      ((OwnedComparable2.indices G cutoff).biUnion (fun j => (A.F j).edgeFinset)) := by
  unfold F
  rw [← lowUnion_edgeFinset A.batch]
  exact A.batch.footprint_disjoint_lowUnion

theorem sources_disjoint_parked :
    Disjoint ((OwnedComparable2.indices G cutoff).biUnion (fun j => (A.F j).edgeFinset))
      A.batch.parked.edgeFinset := by
  unfold F
  rw [← lowUnion_edgeFinset A.batch]
  exact A.batch.lowUnion_disjoint_parked_finset

/-- Prover8's true paid-family bound specialized to the proved six-window budget. -/
theorem paid_card_le (hK : 0 ≤ K) :
    (A.batch.paidUnion.card : ℝ) ≤ 600 * (1 + 2 * K) * (Fintype.card V : ℝ) := by
  have hs : ComparablePreprocessing.supportMass
      (fun j : OwnedComparable2.indices G cutoff => OwnedComparable2.asSubgraph G B hBG j) ≤
      6 * (Fintype.card V : ℝ) := by
    rw [ComparablePreprocessing.supportMass_eq_cast]
    exact_mod_cast sum_input_verts_le G B hBG (OwnedComparable2.indices G cutoff)
  calc
    _ ≤ 100 * (1 + 2 * K) * (6 * (Fintype.card V : ℝ)) :=
      A.batch.paidUnion_card_le_of_supportMass_le hK hs
    _ = _ := by ring

/-- This is the actual batch orientation's quartic profile, not original degrees. -/
theorem parked_profile_le :
    (∑ v, (Nat.size (A.batch.outdegree v) : ℝ) ^ 4) ≤
      (19683 / 2 : ℝ) * (Fintype.card V : ℝ) :=
  A.batch.parked_profile_le_six_nat
    (sum_input_verts_le G B hBG (OwnedComparable2.indices G cutoff))

end Output

/-- Run the actual hundred-round preprocessing and certify the actual low family.
All graph hypotheses concern only the eligible input graph and fixed reservoir.
The approximation is the sole remaining global mathematical input. -/
def preprocess (R : OwnedReservoir.Reservoir q O)
    (happrox : CFSApproximation.OrderApproximation.{u} K ((1 : ℝ) / 10))
    (hK : 0 ≤ K) (B : SimpleGraph V) (hBG : B ≤ G)
    (cutoff : ℕ) (hcutoff : 0 < cutoff)
    (hbank : Disjoint B.edgeFinset (banks R))
    (hgood : ∀ u v, B.Adj u v → u ∉ OwnedReservoir.badVertices O R.pool)
    (hlarge : ∀ u v, B.Adj u v → cutoff ≤ OwnedDegreeBins.rank (G.degree u)) :
    Output R B hBG cutoff K := by
  let P := runBatch happrox hK G B hBG (OwnedComparable2.indices G cutoff)
  exact ⟨P, family_of_batch R P
    (fun j hj => hcutoff.trans_le ((OwnedComparable2.mem_indices G cutoff j).mp hj).1)
    hbank hgood, inputUnion_eq_comparable P (by
      intro u v huv
      rw [rho_eq_parent]
      exact hlarge u v huv)⟩

/-- Explicit existential form: the returned graph family is the concrete low
family of the returned actual batch, and is bottom outside the canonical indices. -/
theorem exists_preprocessed_family (R : OwnedReservoir.Reservoir q O)
    (happrox : CFSApproximation.OrderApproximation.{u} K ((1 : ℝ) / 10))
    (hK : 0 ≤ K) (B : SimpleGraph V) (hBG : B ≤ G)
    (cutoff : ℕ) (hcutoff : 0 < cutoff)
    (hbank : Disjoint B.edgeFinset (banks R))
    (hgood : ∀ u v, B.Adj u v → u ∉ OwnedReservoir.badVertices O R.pool)
    (hlarge : ∀ u v, B.Adj u v → cutoff ≤ OwnedDegreeBins.rank (G.degree u)) :
    ∃ (P : Batch G B hBG (OwnedComparable2.indices G cutoff) K)
      (F : ℕ → SimpleGraph V),
      F = lowFamily P ∧ Family R (OwnedComparable2.indices G cutoff) F ∧
      P.inputUnion = OwnedComparable2.comparable G B := by
  let A := preprocess R happrox hK B hBG cutoff hcutoff hbank hgood hlarge
  exact ⟨A.batch, A.F, rfl, A.family_F, A.input_eq⟩

end ComparableAssembly32.Preprocess

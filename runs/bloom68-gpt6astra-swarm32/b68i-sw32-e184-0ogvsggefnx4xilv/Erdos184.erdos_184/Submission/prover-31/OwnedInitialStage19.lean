import Submission.OwnedReservoir
import Submission.OwnedBankOrientationBridge
import Submission.InitialSingleton23

/-!
# Canonical initial deletion from an owned reservoir

The low vertices are original-degree bins through an arbitrary fixed cutoff
(with bin zero as the default); bad vertices are the actual failed owners of
the fixed reservoir. All degrees and ranks here refer
to the original graph. Reserved banks are never deleted merely because a
terminal is low or bad.
-/

namespace OwnedInitialStage19

open OwnedDegreeBins OwnedSpokeScales OwnedOrientation23 OwnedReservoir

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable section

/-- All original degree bins through a fixed cutoff. The cutoff is independent
of the graph order in applications; the reservoir itself is unchanged. -/
def lowThrough (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) : Finset V :=
  Finset.univ.filter (fun v => rank (G.degree v) ≤ K)

omit [DecidableEq V] in
@[simp] theorem mem_lowThrough (K : ℕ) {v : V} :
    v ∈ lowThrough G K ↔ rank (G.degree v) ≤ K := by
  classical
  simp only [lowThrough, Finset.mem_filter, Finset.mem_univ, true_and]

omit [DecidableEq V] in
theorem degree_le_of_mem_lowThrough {K : ℕ} {v : V}
    (hv : v ∈ lowThrough G K) : G.degree v ≤ degreeBound K :=
  (rank_le_iff (G.degree v) K).mp (mem_lowThrough K |>.mp hv)

omit [DecidableEq V] in
theorem rank_gt_of_not_mem_lowThrough {K : ℕ} {v : V}
    (hv : v ∉ lowThrough G K) : K < rank (G.degree v) := by
  exact Nat.lt_of_not_ge (fun h => hv ((mem_lowThrough K).mpr h))

omit [DecidableEq V] in
theorem lowThrough_degree_sum_le (K : ℕ) :
    ∑ v ∈ lowThrough G K, G.degree v ≤ degreeBound K * Fintype.card V := by
  calc
    (∑ v ∈ lowThrough G K, G.degree v) ≤
        ∑ _v ∈ lowThrough G K, degreeBound K :=
      Finset.sum_le_sum (fun _ h => degree_le_of_mem_lowThrough h)
    _ = (lowThrough G K).card * degreeBound K := by simp
    _ ≤ Fintype.card V * degreeBound K :=
      Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    _ = degreeBound K * Fintype.card V := Nat.mul_comm _ _

/-- The canonical low set, with no additional size-dependent cutoff. -/
def low (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  vertices (fun v => G.degree v) 0

omit [DecidableEq V] in
@[simp] theorem mem_low {v : V} :
    v ∈ low G ↔ rank (G.degree v) = 0 := mem_vertices _ _ _

omit [DecidableEq V] in
theorem degree_le_of_mem_low {v : V} (hv : v ∈ low G) :
    G.degree v ≤ degreeBound 0 := vertices_upper (fun v => G.degree v) hv

omit [DecidableEq V] in
theorem positive_of_not_mem_low {v : V} (hv : v ∉ low G) :
    0 < rank (G.degree v) := by
  exact Nat.pos_of_ne_zero (fun h => hv (mem_low.mpr h))

omit [DecidableEq V] in
theorem low_degree_sum_le :
    ∑ v ∈ low G, G.degree v ≤ degreeBound 0 * Fintype.card V := by
  calc
    (∑ v ∈ low G, G.degree v) ≤ ∑ _v ∈ low G, degreeBound 0 :=
      Finset.sum_le_sum (fun _ h => degree_le_of_mem_low h)
    _ = (low G).card * degreeBound 0 := by simp
    _ ≤ Fintype.card V * degreeBound 0 := by
      exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    _ = degreeBound 0 * Fintype.card V := Nat.mul_comm _ _

variable {q : ℕ} {O : Ownership G} (R : Reservoir q O)

/-- A reservoir is indexed by original-owner rank, not by a terminal's rank. -/
def ownerPool (v : V) : Finset V := R.pool (rank (G.degree v))

/-- The actual original physical bank graph. -/
def reserved : SimpleGraph V :=
  OwnedBankGraph.reservedGraph G (OwnedBankOrientationBridge.owner O) (ownerPool R)

omit [DecidableEq V] in
@[simp] theorem lowThrough_zero : lowThrough G 0 = low G := by
  ext v
  rw [mem_lowThrough, mem_low, Nat.le_zero]

theorem reserved_le : reserved R ≤ G :=
  OwnedBankGraph.reservedGraph_le _ _ _

@[simp] theorem bank_eq_spokeBank (v : V) :
    OwnedBankGraph.bank G (OwnedBankOrientationBridge.owner O) (ownerPool R) v =
      O.spokeBank v (R.pool (rank (G.degree v))) :=
  OwnedBankOrientationBridge.bank_eq_spokeBank O (ownerPool R) v

@[simp] theorem mem_badVertices {v : V} :
    v ∈ badVertices O R.pool ↔
      0 < rank (G.degree v) ∧
      (O.spokeBank v (R.pool (rank (G.degree v)))).card <
        8 * reserve (rank (G.degree v)) := by
  classical
  constructor
  · intro hv
    obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hbin, hbad⟩ := Finset.mem_filter.mp hv
    have he : rank (G.degree v) = j := (mem_vertices (fun w => G.degree w) j v).mp hbin
    subst j
    exact ⟨((mem_positiveIndices (fun w => G.degree w) _).mp hj).2, hbad⟩
  · rintro ⟨hp, hb⟩
    refine Finset.mem_biUnion.mpr ⟨rank (G.degree v), ?_, ?_⟩
    · exact (mem_positiveIndices (fun w => G.degree w) _).mpr
        ⟨(mem_indices (fun w => G.degree w) _).mpr ⟨v, rfl⟩, hp⟩
    · exact Finset.mem_filter.mpr ⟨(mem_vertices (fun w => G.degree w) _ v).mpr rfl, hb⟩

theorem low_bad_disjoint : Disjoint (low G) (badVertices O R.pool) := by
  apply Finset.disjoint_left.mpr
  intro v hl hb
  have he := mem_low.mp hl
  have hp := (mem_badVertices R).mp hb |>.1
  omega

theorem bank_large_of_good {v : V} (hl : v ∉ low G)
    (hb : v ∉ badVertices O R.pool) :
    8 * reserve (rank (G.degree v)) ≤
      (OwnedBankGraph.bank G (OwnedBankOrientationBridge.owner O) (ownerPool R) v).card := by
  rw [bank_eq_spokeBank]
  exact R.bank_large_of_positive v (positive_of_not_mem_low hl) hb

/-- Eligibility is measured at the owner, not at the future spoke terminal. -/
theorem good_iff {v : V} :
    (v ∉ low G ∧ v ∉ badVertices O R.pool) ↔
      0 < rank (G.degree v) ∧
      8 * reserve (rank (G.degree v)) ≤
        (O.spokeBank v (R.pool (rank (G.degree v)))).card := by
  constructor
  · rintro ⟨hl, hb⟩
    exact ⟨positive_of_not_mem_low hl,
      R.bank_large_of_positive v (positive_of_not_mem_low hl) hb⟩
  · rintro ⟨hp, hc⟩
    constructor
    · intro hl
      have he := mem_low.mp hl
      omega
    · intro hb
      have hb' := ((mem_badVertices R).mp hb).2
      omega

@[simp] theorem reserved_edgeSet :
    (reserved R).edgeSet =
      ((Finset.univ.biUnion (fun v => O.spokeBank v
        (R.pool (rank (G.degree v))))) : Set (Sym2 V)) := by
  rw [reserved, OwnedBankGraph.reservedGraph_edgeSet,
    OwnedBankOrientationBridge.reservedEdges_eq]
  rfl

/-- The physical reserved bank at each owner is a subset of the same `S`. -/
theorem spokeBank_subset_reserved (v : V) :
    (O.spokeBank v (R.pool (rank (G.degree v))) : Set (Sym2 V)) ⊆
      (reserved R).edgeSet := by
  rw [reserved_edgeSet]
  intro e he
  exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, he⟩

theorem exceptionalThrough_degree_sum_le (K : ℕ) :
    (∑ v ∈ lowThrough G K, G.degree v) + (∑ v ∈ badVertices O R.pool, G.degree v) ≤
      (degreeBound K + 4) * Fintype.card V := by
  calc
    _ ≤ degreeBound K * Fintype.card V + 4 * Fintype.card V :=
      Nat.add_le_add (lowThrough_degree_sum_le K) R.badDegree_nat_le_four_card
    _ = _ := by rw [Nat.add_mul]

theorem exceptional_degree_sum_le :
    (∑ v ∈ low G, G.degree v) + (∑ v ∈ badVertices O R.pool, G.degree v) ≤
      (degreeBound 0 + 4) * Fintype.card V := by
  have hl := low_degree_sum_le (G := G)
  have hb := R.badDegree_nat_le_four_card
  calc
    _ ≤ degreeBound 0 * Fintype.card V + 4 * Fintype.card V := Nat.add_le_add hl hb
    _ = _ := by rw [Nat.add_mul]

/-- Actual paid original edges at the chosen finite-bin cutoff. Reserved edges
remain in `reserved R`, including edges incident with low or bad terminals. -/
def paid (K : ℕ) : SimpleGraph V :=
  InitialDeletion23.paid G (reserved R) (lowThrough G K) (badVertices O R.pool)

/-- Actual eligible original edges; both endpoints are high and nonbad owners. -/
def eligible (K : ℕ) : SimpleGraph V :=
  InitialDeletion23.eligible G (reserved R) (lowThrough G K) (badVertices O R.pool)

theorem paid_le (K : ℕ) : paid R K ≤ G :=
  InitialDeletion23.paid_le _ _ _ _

theorem eligible_le (K : ℕ) : eligible R K ≤ G :=
  InitialDeletion23.eligible_le _ _ _ _

theorem eligible_le_nonreserved (K : ℕ) : eligible R K ≤ G \ reserved R :=
  InitialDeletion23.eligible_le_sdiff _ _ _ _

@[simp] theorem eligible_adj (K : ℕ) (v w : V) :
    (eligible R K).Adj v w ↔
      G.Adj v w ∧ ¬ (reserved R).Adj v w ∧
      K < rank (G.degree v) ∧ v ∉ badVertices O R.pool ∧
      K < rank (G.degree w) ∧ w ∉ badVertices O R.pool := by
  rw [eligible, InitialDeletion23.eligible_adj]
  simp only [mem_lowThrough, not_le]

theorem eligible_owners {K : ℕ} {v w : V} (h : (eligible R K).Adj v w) :
    K < rank (G.degree v) ∧ v ∉ badVertices O R.pool ∧
    K < rank (G.degree w) ∧ w ∉ badVertices O R.pool :=
  ((eligible_adj R K v w).mp h).2.2

/-- The reserve guarantee is required at actual eligible endpoints only. -/
theorem eligible_banks {K : ℕ} {v w : V} (h : (eligible R K).Adj v w) :
    8 * reserve (rank (G.degree v)) ≤
        (O.spokeBank v (ownerPool R v)).card ∧
      8 * reserve (rank (G.degree w)) ≤
        (O.spokeBank w (ownerPool R w)).card := by
  obtain ⟨hv, hvb, hw, hwb⟩ := eligible_owners R h
  exact ⟨R.bank_large_of_positive v (Nat.zero_le K |>.trans_lt hv) hvb,
    R.bank_large_of_positive w (Nat.zero_le K |>.trans_lt hw) hwb⟩

theorem partition (K : ℕ) : reserved R ⊔ paid R K ⊔ eligible R K = G :=
  InitialDeletion23.reserved_sup_paid_sup_eligible _ _ (reserved_le R) _ _

theorem disjoint_reserved_paid (K : ℕ) : Disjoint (reserved R) (paid R K) :=
  InitialDeletion23.reserved_disjoint_paid _ _ _ _

theorem disjoint_reserved_eligible (K : ℕ) : Disjoint (reserved R) (eligible R K) :=
  InitialDeletion23.reserved_disjoint_eligible _ _ _ _

theorem disjoint_paid_eligible (K : ℕ) : Disjoint (paid R K) (eligible R K) :=
  InitialDeletion23.paid_disjoint_eligible _ _ _ _

theorem edgeSet_partition (K : ℕ) :
    G.edgeSet = (reserved R).edgeSet ∪ (paid R K).edgeSet ∪ (eligible R K).edgeSet :=
  InitialDeletion23.edgeSet_partition _ _ (reserved_le R) _ _

open scoped Classical in
theorem edgeFinset_partition (K : ℕ) :
    G.edgeFinset = (reserved R).edgeFinset ∪ (paid R K).edgeFinset ∪
      (eligible R K).edgeFinset := by
  apply Finset.coe_injective
  simpa only [Finset.coe_union, SimpleGraph.coe_edgeFinset] using edgeSet_partition R K

open scoped Classical in
theorem card_edgeFinset_partition (K : ℕ) :
    G.edgeFinset.card = (reserved R).edgeFinset.card + (paid R K).edgeFinset.card +
      (eligible R K).edgeFinset.card := by
  classical
  have h := InitialDeletion23.card_edgeFinset_partition G (reserved R) (reserved_le R)
    (lowThrough G K) (badVertices O R.pool)
  simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at h ⊢
  convert h using 1
  congr 2

open scoped Classical in
theorem card_paid_le (K : ℕ) :
    (paid R K).edgeFinset.card ≤ (degreeBound K + 4) * Fintype.card V := by
  classical
  have h := (InitialDeletion23.card_paid_le G (reserved R) (lowThrough G K)
    (badVertices O R.pool)).trans (exceptionalThrough_degree_sum_le R K)
  simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at h ⊢
  convert h using 1 <;> congr 2

open scoped Classical in
/-- Initial singleton pieces live in the ORIGINAL graph's subgraph type. This
is an exact partial edge partition, not a decomposition of all original edges. -/
theorem exists_initial_family (K : ℕ) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H => H.edgeSet) ∧
      (⋃ H ∈ D, H.edgeSet) = (paid R K).edgeSet ∧
      D.card = (paid R K).edgeFinset.card ∧
      D.card ≤ (degreeBound K + 4) * Fintype.card V ∧
      (∀ H ∈ D, Disjoint H.edgeSet (reserved R).edgeSet ∧
        Disjoint H.edgeSet (eligible R K).edgeSet) := by
  classical
  obtain ⟨D, hgood, hdis, hcov, hcard⟩ :=
    InitialDeletion23.exists_paid_singleton_family G (reserved R) (lowThrough G K)
      (badVertices O R.pool)
  change (⋃ H ∈ D, H.edgeSet) = (paid R K).edgeSet at hcov
  have hcard' : D.card = (paid R K).edgeFinset.card := by
    simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hcard ⊢
    convert hcard using 1
    congr 2
  refine ⟨D, hgood, hdis, hcov, hcard', hcard'.le.trans (card_paid_le R K), ?_⟩
  intro H hH
  have hsub : H.edgeSet ⊆ (paid R K).edgeSet := by
    rw [← hcov]
    exact Set.subset_iUnion_of_subset H (Set.subset_iUnion_of_subset hH Set.Subset.rfl)
  exact ⟨(SimpleGraph.disjoint_edgeSet.mpr (disjoint_reserved_paid R K)).symm.mono_left hsub,
    (SimpleGraph.disjoint_edgeSet.mpr (disjoint_paid_eligible R K)).mono_left hsub⟩

open scoped Classical in
/-- Real-cost form for the final decomposition ledger. -/
theorem exists_initial_family_real (K : ℕ) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H => H.edgeSet) ∧
      (⋃ H ∈ D, H.edgeSet) = (paid R K).edgeSet ∧
      (D.card : ℝ) ≤ ((degreeBound K : ℝ) + 4) * (Fintype.card V : ℝ) ∧
      (∀ H ∈ D, Disjoint H.edgeSet (reserved R).edgeSet ∧
        Disjoint H.edgeSet (eligible R K).edgeSet) := by
  obtain ⟨D, hg, hd, hc, _, hb, hrem⟩ := exists_initial_family R K
  refine ⟨D, hg, hd, hc, ?_, hrem⟩
  exact_mod_cast hb

end
end OwnedInitialStage19

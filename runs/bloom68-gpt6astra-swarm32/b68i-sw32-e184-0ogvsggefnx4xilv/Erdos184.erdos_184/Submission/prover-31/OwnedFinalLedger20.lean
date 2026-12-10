import Submission.GlobalDecomposition26

/-!
# The original-edge ledger after the comparable and far absorption phases

The original edges first split into reserved, initial-payment, and eligible
edges.  Eligible edges split into comparable, parked-X, and far edges; comparable
edges split into CFS payments, parked-Y, and the bounded-degree remainder.  The two
absorption phases use disjoint subsets of the ORIGINAL reserve.  This module
proves that the four paid footprints and the remaining X/Y/unused-reserve graph
partition exactly the original edges, and discharges the physical ledger inputs
of `GlobalDecomposition26.exists_finish_bound`.

No vertex-disjointness, graph decomposition oracle, sampling, or absorption
existence is asserted.  In particular, spending spokes never returns them to the
reserve.  Piece goodness and the ONE residual cleanup remain explicit inputs.
-/

namespace OwnedFinalLedger20

open scoped BigOperators

set_option maxHeartbeats 1000000

section FiniteSets

variable {α : Type*} [DecidableEq α]

/-- A three-way partition of a physical edge set.  Empty parts are allowed. -/
structure Partition3 (E A B C : Finset α) : Prop where
  ab : Disjoint A B
  ac : Disjoint A C
  bc : Disjoint B C
  cover : A ∪ B ∪ C = E

namespace Partition3

variable {E A B C : Finset α} (h : Partition3 E A B C)

include h

theorem mem_iff (e : α) : e ∈ E ↔ e ∈ A ∨ e ∈ B ∨ e ∈ C := by
  rw [← h.cover]
  simp only [Finset.mem_union]
  aesop

theorem left_subset : A ⊆ E := by
  intro e he
  exact (h.mem_iff e).mpr (Or.inl he)

theorem middle_subset : B ⊆ E := by
  intro e he
  exact (h.mem_iff e).mpr (Or.inr (Or.inl he))

theorem right_subset : C ⊆ E := by
  intro e he
  exact (h.mem_iff e).mpr (Or.inr (Or.inr he))

theorem exclusive (e : α) :
    (e ∈ A → e ∉ B) ∧ (e ∈ A → e ∉ C) ∧ (e ∈ B → e ∉ C) :=
  ⟨fun ha => Finset.disjoint_left.mp h.ab ha,
    fun ha => Finset.disjoint_left.mp h.ac ha,
    fun hb => Finset.disjoint_left.mp h.bc hb⟩

end Partition3

/-- Physical source ledger.  The fields are actual original edge finsets, not
role-labelled copies.  `compSpokes` and `farSpokes` are permanently spent reserve
edges; they need not have disjoint endpoint sets. -/
structure Ledger (E : Finset α) where
  reserve : Finset α
  initial : Finset α
  eligible : Finset α
  comparable : Finset α
  parkedX : Finset α
  far : Finset α
  cfsPaid : Finset α
  parkedY : Finset α
  compRemaining : Finset α
  compSpokes : Finset α
  farSpokes : Finset α
  initial_partition : Partition3 E reserve initial eligible
  eligible_partition : Partition3 eligible comparable parkedX far
  comparable_partition : Partition3 comparable cfsPaid parkedY compRemaining
  compSpokes_subset : compSpokes ⊆ reserve
  farSpokes_subset : farSpokes ⊆ reserve
  spokes_disjoint : Disjoint compSpokes farSpokes

namespace Ledger

/-- Construct the ledger from sequential freshness: far spokes are chosen from
what remains after comparable spokes.  The disjointness fields are derived. -/
def ofSequential {E S I B C X F P Y Fc SC SF : Finset α}
    (h0 : Partition3 E S I B) (h1 : Partition3 B C X F)
    (h2 : Partition3 C P Y Fc) (hsc : SC ⊆ S) (hsf : SF ⊆ S \ SC) : Ledger E where
  reserve := S
  initial := I
  eligible := B
  comparable := C
  parkedX := X
  far := F
  cfsPaid := P
  parkedY := Y
  compRemaining := Fc
  compSpokes := SC
  farSpokes := SF
  initial_partition := h0
  eligible_partition := h1
  comparable_partition := h2
  compSpokes_subset := hsc
  farSpokes_subset := hsf.trans Finset.sdiff_subset
  spokes_disjoint := Finset.disjoint_left.mpr fun _ hsc hsf' =>
    (Finset.mem_sdiff.mp (hsf hsf')).2 hsc

variable {E : Finset α} (L : Ledger E)

/-- The original reserve after BOTH permanent consumption phases. -/
def unusedReserve : Finset α := L.reserve \ (L.compSpokes ∪ L.farSpokes)

/-- The only physical edges left for the final orientation-profile call. -/
def residual : Finset α := L.parkedX ∪ L.parkedY ∪ L.unusedReserve

/-- Initial singles, CFS outputs, comparable absorption, and far absorption. -/
def paid : Fin 4 → Finset α :=
  ![L.initial, L.cfsPaid, L.compRemaining ∪ L.compSpokes, L.far ∪ L.farSpokes]

@[simp] theorem paid_zero : L.paid 0 = L.initial := rfl
@[simp] theorem paid_one : L.paid 1 = L.cfsPaid := rfl
@[simp] theorem paid_two : L.paid 2 = L.compRemaining ∪ L.compSpokes := rfl
@[simp] theorem paid_three : L.paid 3 = L.far ∪ L.farSpokes := rfl

/-- A pointwise form of the original source partition, used for exact ledger
checking.  No property of the endpoints of an edge is relevant. -/
theorem source_constraints (e : α) :
    (e ∈ E ↔ e ∈ L.reserve ∨ e ∈ L.initial ∨ e ∈ L.eligible) ∧
    (e ∈ L.eligible ↔ e ∈ L.comparable ∨ e ∈ L.parkedX ∨ e ∈ L.far) ∧
    (e ∈ L.comparable ↔ e ∈ L.cfsPaid ∨ e ∈ L.parkedY ∨ e ∈ L.compRemaining) ∧
    (e ∈ L.reserve → e ∉ L.initial) ∧
    (e ∈ L.reserve → e ∉ L.eligible) ∧
    (e ∈ L.initial → e ∉ L.eligible) ∧
    (e ∈ L.comparable → e ∉ L.parkedX) ∧
    (e ∈ L.comparable → e ∉ L.far) ∧
    (e ∈ L.parkedX → e ∉ L.far) ∧
    (e ∈ L.cfsPaid → e ∉ L.parkedY) ∧
    (e ∈ L.cfsPaid → e ∉ L.compRemaining) ∧
    (e ∈ L.parkedY → e ∉ L.compRemaining) ∧
    (e ∈ L.compSpokes → e ∈ L.reserve) ∧
    (e ∈ L.farSpokes → e ∈ L.reserve) ∧
    (e ∈ L.compSpokes → e ∉ L.farSpokes) := by
  obtain ⟨h01, h02, h12⟩ := L.initial_partition.exclusive e
  obtain ⟨h34, h35, h45⟩ := L.eligible_partition.exclusive e
  obtain ⟨h67, h68, h78⟩ := L.comparable_partition.exclusive e
  exact ⟨L.initial_partition.mem_iff e, L.eligible_partition.mem_iff e,
    L.comparable_partition.mem_iff e, h01, h02, h12, h34, h35, h45, h67, h68, h78,
    fun he => L.compSpokes_subset he, fun he => L.farSpokes_subset he,
    fun he => Finset.disjoint_left.mp L.spokes_disjoint he⟩

theorem paid_pairwise :
    Set.PairwiseDisjoint (Set.univ : Set (Fin 4)) L.paid := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro e hi hj
  have hs := L.source_constraints e
  fin_cases i <;> fin_cases j <;>
    simp [paid] at hi hj <;>
    aesop

theorem paid_disjoint_residual (i : Fin 4) : Disjoint (L.paid i) L.residual := by
  apply Finset.disjoint_left.mpr
  intro e hi hr
  have hs := L.source_constraints e
  simp only [residual, unusedReserve, Finset.mem_union, Finset.mem_sdiff] at hr
  fin_cases i <;>
    simp [paid] at hi <;>
    aesop

theorem paid_union_residual : Finset.univ.biUnion L.paid ∪ L.residual = E := by
  ext e
  have hs := L.source_constraints e
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  have hp : (∃ i : Fin 4, e ∈ L.paid i) ↔
      e ∈ L.initial ∨ e ∈ L.cfsPaid ∨ e ∈ L.compRemaining ∨
        e ∈ L.compSpokes ∨ e ∈ L.far ∨ e ∈ L.farSpokes := by
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i <;>
        simp [paid] at hi <;>
        aesop
    · rintro (hi | hp | hc | hsc | hf | hsf)
      · exact ⟨0, hi⟩
      · exact ⟨1, hp⟩
      · exact ⟨2, Finset.mem_union.mpr (Or.inl hc)⟩
      · exact ⟨2, Finset.mem_union.mpr (Or.inr hsc)⟩
      · exact ⟨3, Finset.mem_union.mpr (Or.inl hf)⟩
      · exact ⟨3, Finset.mem_union.mpr (Or.inr hsf)⟩
  rw [hp]
  simp only [residual, unusedReserve, Finset.mem_union, Finset.mem_sdiff]
  by_cases hc : e ∈ L.compSpokes <;> by_cases hf : e ∈ L.farSpokes <;> aesop

theorem residual_subset : L.residual ⊆ E := by
  intro e he
  have he' : e ∈ Finset.univ.biUnion L.paid ∪ L.residual := Finset.mem_union_right _ he
  rwa [L.paid_union_residual] at he'

theorem paid_subset (i : Fin 4) : L.paid i ⊆ E := by
  intro e he
  rw [← L.paid_union_residual]
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩)

theorem residual_components_partition :
    Partition3 L.residual L.parkedX L.parkedY L.unusedReserve := by
  refine ⟨?_, ?_, ?_, rfl⟩
  all_goals
    apply Finset.disjoint_left.mpr
    intro e he hf
    have hs := L.source_constraints e
    try simp only [unusedReserve, Finset.mem_sdiff, Finset.mem_union] at hf
    aesop

theorem unusedReserve_eq_sequential :
    L.unusedReserve = (L.reserve \ L.compSpokes) \ L.farSpokes := by
  ext e
  simp only [unusedReserve, Finset.mem_sdiff, Finset.mem_union]
  aesop

theorem compSpokes_disjoint_unused : Disjoint L.compSpokes L.unusedReserve := by
  apply Finset.disjoint_left.mpr
  intro e hc hu
  simp only [unusedReserve, Finset.mem_sdiff, Finset.mem_union] at hu
  aesop

theorem farSpokes_disjoint_unused : Disjoint L.farSpokes L.unusedReserve := by
  apply Finset.disjoint_left.mpr
  intro e hf hu
  simp only [unusedReserve, Finset.mem_sdiff, Finset.mem_union] at hu
  aesop

/-- The reserve is accounted for exactly, without making emitted spokes reusable. -/
theorem reserve_partition :
    Partition3 L.reserve L.compSpokes L.farSpokes L.unusedReserve := by
  refine ⟨L.spokes_disjoint, L.compSpokes_disjoint_unused, L.farSpokes_disjoint_unused, ?_⟩
  ext e
  have hsc : e ∈ L.compSpokes → e ∈ L.reserve := fun h => L.compSpokes_subset h
  have hsf : e ∈ L.farSpokes → e ∈ L.reserve := fun h => L.farSpokes_subset h
  simp only [unusedReserve, Finset.mem_union, Finset.mem_sdiff]
  by_cases hc : e ∈ L.compSpokes <;> by_cases hf : e ∈ L.farSpokes <;> aesop

theorem unusedReserve_subset : L.unusedReserve ⊆ L.reserve := Finset.sdiff_subset

theorem unusedReserve_card :
    L.unusedReserve.card = L.reserve.card - (L.compSpokes.card + L.farSpokes.card) := by
  rw [unusedReserve, Finset.card_sdiff_of_subset
    (Finset.union_subset L.compSpokes_subset L.farSpokes_subset),
    Finset.card_union_of_disjoint L.spokes_disjoint]

end Ledger
end FiniteSets

section Graphs

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Turn an actual graph partition into the exact physical-edge partition used
by the ledger.  All edge-finset instances are exposed, not fixed classically. -/
theorem partition3_of_graphs (G A B C : SimpleGraph V)
    [Fintype G.edgeSet] [Fintype A.edgeSet] [Fintype B.edgeSet] [Fintype C.edgeSet]
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hcover : A ⊔ B ⊔ C = G) :
    Partition3 G.edgeFinset A.edgeFinset B.edgeFinset C.edgeFinset := by
  refine ⟨SimpleGraph.disjoint_edgeFinset.mpr hab,
    SimpleGraph.disjoint_edgeFinset.mpr hac, SimpleGraph.disjoint_edgeFinset.mpr hbc, ?_⟩
  apply Finset.coe_injective
  simpa only [Finset.coe_union, SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_sup] using
    congrArg SimpleGraph.edgeSet hcover

namespace Ledger

variable {G : SimpleGraph V} [Fintype G.edgeSet] (L : Ledger G.edgeFinset)

/-- The actual remaining simple graph.  Its finset is exact because the ledger
already proves that the residual is a subset of ORIGINAL graph edges. -/
def residualGraph : SimpleGraph V := SimpleGraph.fromEdgeSet (L.residual : Set (Sym2 V))

omit [Fintype V] in
theorem residualGraph_edgeFinset [Fintype L.residualGraph.edgeSet] :
    L.residualGraph.edgeFinset = L.residual := by
  ext e
  rw [SimpleGraph.mem_edgeFinset]
  change e ∈ (SimpleGraph.fromEdgeSet (L.residual : Set (Sym2 V))).edgeSet ↔ e ∈ L.residual
  simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
  exact ⟨And.left, fun he =>
    ⟨he, G.not_isDiag_of_mem_edgeFinset (L.residual_subset he)⟩⟩

theorem residualGraph_le : L.residualGraph ≤ G := by
  classical
  apply SimpleGraph.edgeFinset_subset_edgeFinset.mp
  rw [L.residualGraph_edgeFinset]
  exact L.residual_subset

/-- A caller's actual remaining graph is the canonical residual as soon as its
physical footprint is the one in the source ledger. -/
theorem residualGraph_eq_of_edges (R : SimpleGraph V) [Fintype R.edgeSet]
    (hR : R.edgeFinset = L.residual) : L.residualGraph = R := by
  classical
  apply SimpleGraph.edgeFinset_inj.mp
  rw [L.residualGraph_edgeFinset, hR]

/-- Exact identification with the parked-X / parked-Y / unused-bank union,
including actual graph-level edge disjointness for the final orientation union. -/
theorem residual_components (X Y U : SimpleGraph V)
    [Fintype X.edgeSet] [Fintype Y.edgeSet] [Fintype U.edgeSet]
    (hX : X.edgeFinset = L.parkedX) (hY : Y.edgeFinset = L.parkedY)
    (hU : U.edgeFinset = L.unusedReserve) :
    Disjoint X Y ∧ Disjoint X U ∧ Disjoint Y U ∧
      X ⊔ Y ⊔ U = L.residualGraph := by
  classical
  have hp := L.residual_components_partition
  refine ⟨SimpleGraph.disjoint_edgeFinset.mp ?_,
    SimpleGraph.disjoint_edgeFinset.mp ?_, SimpleGraph.disjoint_edgeFinset.mp ?_, ?_⟩
  · simpa only [hX, hY] using hp.ab
  · simpa only [hX, hU] using hp.ac
  · simpa only [hY, hU] using hp.bc
  · apply SimpleGraph.edgeFinset_inj.mp
    simp only [SimpleGraph.edgeFinset_sup, hX, hY, hU, L.residualGraph_edgeFinset]
    exact hp.cover

/-- The physical ledger hypotheses of the final finite-family gluing theorem
are consequences of the three source partitions and the two fresh bank subsets.
Only the four ACTUAL output footprints are supplied by the phase algorithms. -/
theorem family_ledger (D : Fin 4 → Finset G.Subgraph)
    (hfoot : ∀ i, GlobalDecomposition26.footprint (D i) = L.paid i)
    (R : SimpleGraph V) [Fintype R.edgeSet]
    (hR : R.edgeFinset = L.residual) :
    R ≤ G ∧
      Set.PairwiseDisjoint (Set.univ : Set (Fin 4))
        (fun i => GlobalDecomposition26.footprint (D i)) ∧
      (∀ i, Disjoint (GlobalDecomposition26.footprint (D i)) R.edgeFinset) ∧
      Finset.univ.biUnion (fun i => GlobalDecomposition26.footprint (D i)) ∪
        R.edgeFinset = G.edgeFinset := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply SimpleGraph.edgeFinset_subset_edgeFinset.mp
    simpa only [hR] using L.residual_subset
  · intro i _ j _ hij
    change Disjoint (GlobalDecomposition26.footprint (D i))
      (GlobalDecomposition26.footprint (D j))
    rw [hfoot i, hfoot j]
    exact L.paid_pairwise (Set.mem_univ _) (Set.mem_univ _) hij
  · intro i
    rw [hfoot i, hR]
    exact L.paid_disjoint_residual i
  · simp only [hfoot, hR]
    exact L.paid_union_residual

open Classical in
/-- Native final decomposition, with all cross-phase original-edge ledger
hypotheses discharged.  The residual is decomposed EXACTLY ONCE.  `hcleanup`
can be filled by the final orientation-profile theorem on `R`. -/
theorem exists_finish_bound (D : Fin 4 → Finset G.Subgraph)
    (hfoot : ∀ i, GlobalDecomposition26.footprint (D i) = L.paid i)
    (R : SimpleGraph V) [Fintype R.edgeSet]
    (hR : R.edgeFinset = L.residual) (cost : Fin 4 → ℝ) (b : ℝ)
    (hlocal : ∀ i, Set.PairwiseDisjoint (D i : Set G.Subgraph) Subgraph.edgeSet)
    (hgood : ∀ i, ∀ H ∈ D i, GlobalDecomposition26.Good H.coe)
    (hcost : ∀ i, ((D i).card : ℝ) ≤ cost i)
    (hcleanup : ∃ DR : Finset R.Subgraph,
      (∀ H ∈ DR, GlobalDecomposition26.Good H.coe) ∧
      IsDecomposition R DR ∧ (DR.card : ℝ) ≤ b) :
    ∃ F : Finset G.Subgraph,
      (∀ H ∈ F, GlobalDecomposition26.Good H.coe) ∧ IsDecomposition G F ∧
      (F.card : ℝ) ≤ (∑ i, cost i) + b := by
  obtain ⟨hRG, hcross, hres, hcover⟩ := L.family_ledger D hfoot R hR
  apply GlobalDecomposition26.exists_finish_bound Finset.univ D hRG cost b
  · exact fun i _ => hlocal i
  · simpa only [Finset.coe_univ] using hcross
  · intro i _
    apply Finset.disjoint_coe.mp
    have h := Finset.disjoint_coe.mpr (hres i)
    simpa only [SimpleGraph.coe_edgeFinset] using h
  · apply Finset.coe_injective
    have h := congrArg (fun s : Finset (Sym2 V) => (s : Set (Sym2 V))) hcover
    simpa only [Finset.coe_union, Finset.coe_biUnion, SimpleGraph.coe_edgeFinset] using h
  · exact fun i _ => hgood i
  · exact fun i _ => hcost i
  · exact hcleanup

open Classical in
/-- Expanded four-family cost convention for consumers using separate scalar
bills for the initial, CFS, comparable, and far phases. -/
theorem exists_finish_bound_four (D : Fin 4 → Finset G.Subgraph)
    (hfoot : ∀ i, GlobalDecomposition26.footprint (D i) = L.paid i)
    (R : SimpleGraph V) [Fintype R.edgeSet]
    (hR : R.edgeFinset = L.residual) (cost : Fin 4 → ℝ) (b : ℝ)
    (hlocal : ∀ i, Set.PairwiseDisjoint (D i : Set G.Subgraph) Subgraph.edgeSet)
    (hgood : ∀ i, ∀ H ∈ D i, GlobalDecomposition26.Good H.coe)
    (hcost : ∀ i, ((D i).card : ℝ) ≤ cost i)
    (hcleanup : ∃ DR : Finset R.Subgraph,
      (∀ H ∈ DR, GlobalDecomposition26.Good H.coe) ∧
      IsDecomposition R DR ∧ (DR.card : ℝ) ≤ b) :
    ∃ F : Finset G.Subgraph,
      (∀ H ∈ F, GlobalDecomposition26.Good H.coe) ∧ IsDecomposition G F ∧
      (F.card : ℝ) ≤ cost 0 + cost 1 + cost 2 + cost 3 + b := by
  simpa only [Fin.sum_univ_four] using
    L.exists_finish_bound D hfoot R hR cost b hlocal hgood hcost hcleanup

open Classical in
/-- Before any cleanup, the exact original edge count is already conserved.
This is stronger than merely checking that the final family covers G. -/
theorem edge_count_conservation (D : Fin 4 → Finset G.Subgraph)
    (hfoot : ∀ i, GlobalDecomposition26.footprint (D i) = L.paid i)
    (R : SimpleGraph V) [Fintype R.edgeSet]
    (hR : R.edgeFinset = L.residual)
    (hlocal : ∀ i, Set.PairwiseDisjoint (D i : Set G.Subgraph) Subgraph.edgeSet) :
    (∑ i, ∑ H ∈ D i, H.coe.edgeFinset.card) + R.edgeFinset.card = G.edgeFinset.card := by
  obtain ⟨_, hcross, hres, hcover⟩ := L.family_ledger D hfoot R hR
  have hcon := GlobalDecomposition26.edge_count_conservation Finset.univ D R
    (fun i _ => hlocal i) (by simpa only [Finset.coe_univ] using hcross)
  have hdone := hcon (fun i _ => by
    apply Finset.disjoint_coe.mp
    have h := Finset.disjoint_coe.mpr (hres i)
    simpa only [SimpleGraph.coe_edgeFinset] using h) (by
      apply Finset.coe_injective
      have h := congrArg (fun s : Finset (Sym2 V) => (s : Set (Sym2 V))) hcover
      simpa only [Finset.coe_union, Finset.coe_biUnion, SimpleGraph.coe_edgeFinset] using h)
  simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hdone

end Ledger
end Graphs

end OwnedFinalLedger20

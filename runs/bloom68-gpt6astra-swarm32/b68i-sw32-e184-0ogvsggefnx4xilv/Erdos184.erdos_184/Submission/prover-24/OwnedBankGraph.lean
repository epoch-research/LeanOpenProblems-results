import FormalConjecturesUtil

/-!
# Original-edge ownership, reserved banks, and a permanent used-edge ledger

`owner` is supplied on `Sym2 V`; no default vertex or nonemptiness assumption is needed.
Pools are owner-indexed and may overlap arbitrarily.  All edges are actual unordered
edges of the original graph, not copies indexed by a later role of their vertices.
The bank/ledger results hold for any owner function; only the original-orientation
coverage lemma assumes that the owner of an original edge is one of its endpoints.
-/

open scoped BigOperators Classical

namespace OwnedBankGraph

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) (owner : Sym2 V → V) (pool : V → Finset V)

/-- Original neighbors whose edge is owned by `u`. -/
def outNeighbors (u : V) : Finset V :=
  Finset.univ.filter fun v ↦ G.Adj u v ∧ owner s(u, v) = u

@[simp] theorem mem_outNeighbors {u v : V} :
    v ∈ outNeighbors G owner u ↔ G.Adj u v ∧ owner s(u, v) = u := by
  simp [outNeighbors]

/-- The physical original edges owned by `u` and ending in its pool. -/
def bank (u : V) : Finset (Sym2 V) :=
  (outNeighbors G owner u ∩ pool u).image fun v ↦ s(u, v)

omit [Fintype V] [DecidableEq V] in
/-- Fixing one endpoint makes the unordered-pair constructor injective. -/
theorem mk_left_injective (u : V) : Function.Injective (fun v : V ↦ s(u, v)) :=
  fun _ _ h ↦ Sym2.congr_right.mp h

@[simp] theorem mem_bank {u : V} {e : Sym2 V} :
    e ∈ bank G owner pool u ↔
      ∃ v, G.Adj u v ∧ owner s(u, v) = u ∧ v ∈ pool u ∧ s(u, v) = e := by
  simp [bank, and_assoc]

@[simp] theorem mk_mem_bank {u v : V} :
    s(u, v) ∈ bank G owner pool u ↔
      G.Adj u v ∧ owner s(u, v) = u ∧ v ∈ pool u := by
  rw [bank, Finset.mem_image]
  simp only [Sym2.congr_right, exists_eq_right]
  simp only [Finset.mem_inter, mem_outNeighbors, and_assoc]

theorem bank_card (u : V) :
    (bank G owner pool u).card = (outNeighbors G owner u ∩ pool u).card :=
  Finset.card_image_of_injective _ (mk_left_injective u)

theorem edge_mem_of_mem_bank [Fintype G.edgeSet] {u : V} {e : Sym2 V}
    (he : e ∈ bank G owner pool u) : e ∈ G.edgeFinset := by
  obtain ⟨v, huv, _, _, rfl⟩ := (mem_bank G owner pool).mp he
  simpa using huv

theorem owner_eq_of_mem_bank {u : V} {e : Sym2 V}
    (he : e ∈ bank G owner pool u) : owner e = u := by
  obtain ⟨v, _, ho, _, rfl⟩ := (mem_bank G owner pool).mp he
  exact ho

theorem incident_of_mem_bank {u : V} {e : Sym2 V}
    (he : e ∈ bank G owner pool u) : u ∈ e := by
  obtain ⟨v, _, _, _, rfl⟩ := (mem_bank G owner pool).mp he
  exact Sym2.mem_mk_left u v

/-- Ownership, not disjointness of pools or of vertex roles, separates banks. -/
theorem owner_unique {u v : V} {e : Sym2 V}
    (hu : e ∈ bank G owner pool u) (hv : e ∈ bank G owner pool v) : u = v :=
  (owner_eq_of_mem_bank G owner pool hu).symm.trans (owner_eq_of_mem_bank G owner pool hv)

theorem bank_disjoint {u v : V} (huv : u ≠ v) :
    Disjoint (bank G owner pool u) (bank G owner pool v) := by
  apply Finset.disjoint_left.mpr
  intro e hu hv
  exact huv (owner_unique G owner pool hu hv)

theorem banks_pairwise_disjoint : Pairwise (fun u v ↦ Disjoint (bank G owner pool u) (bank G owner pool v)) :=
  fun _ _ huv ↦ bank_disjoint G owner pool huv

theorem edges_ne_of_different_owners {u v : V} {e f : Sym2 V} (huv : u ≠ v)
    (he : e ∈ bank G owner pool u) (hf : f ∈ bank G owner pool v) : e ≠ f := by
  rintro rfl
  exact huv (owner_unique G owner pool he hf)

theorem card_biUnion_bank (owners : Finset V) :
    (owners.biUnion (bank G owner pool)).card =
      ∑ u ∈ owners, (bank G owner pool u).card := by
  apply Finset.card_biUnion
  intro u _ v _ huv
  exact bank_disjoint G owner pool huv

/-- Every reserved edge appears once, even when the pools overlap. -/
def reservedEdges : Finset (Sym2 V) :=
  Finset.univ.biUnion (bank G owner pool)

@[simp] theorem mem_reservedEdges {e : Sym2 V} :
    e ∈ reservedEdges G owner pool ↔ ∃ u, e ∈ bank G owner pool u := by
  simp only [reservedEdges, Finset.mem_biUnion, Finset.mem_univ, true_and]

theorem bank_subset_reserved (u : V) : bank G owner pool u ⊆ reservedEdges G owner pool :=
  fun _ he ↦ (mem_reservedEdges G owner pool).mpr ⟨u, he⟩

theorem reservedEdges_subset [Fintype G.edgeSet] : reservedEdges G owner pool ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨u, hu⟩ := (mem_reservedEdges G owner pool).mp he
  exact edge_mem_of_mem_bank G owner pool hu

theorem reservedEdges_card :
    (reservedEdges G owner pool).card = ∑ u, (bank G owner pool u).card :=
  card_biUnion_bank G owner pool Finset.univ

theorem mem_bank_iff_reserved_and_owner {u : V} {e : Sym2 V} :
    e ∈ bank G owner pool u ↔ e ∈ reservedEdges G owner pool ∧ owner e = u := by
  constructor
  · intro he
    exact ⟨bank_subset_reserved G owner pool u he, owner_eq_of_mem_bank G owner pool he⟩
  · rintro ⟨he, ho⟩
    obtain ⟨v, hv⟩ := (mem_reservedEdges G owner pool).mp he
    have : v = u := (owner_eq_of_mem_bank G owner pool hv).symm.trans ho
    simpa only [this] using hv

omit [Fintype V] [DecidableEq V] in
/-- `fromEdgeSet` loses no edges when its input is contained in a simple graph. -/
theorem edgeSet_fromEdgeSet_of_subset [Fintype G.edgeSet] {E : Finset (Sym2 V)} (hE : E ⊆ G.edgeFinset) :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet = (E : Set (Sym2 V)) := by
  ext e
  simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
  exact ⟨And.left, fun he ↦ ⟨he, G.not_isDiag_of_mem_edgeFinset (hE he)⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem edgeFinset_fromEdgeSet_of_subset [Fintype G.edgeSet] {E : Finset (Sym2 V)}
    [Fintype (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet] (hE : E ⊆ G.edgeFinset) :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeFinset = E := by
  apply Finset.coe_injective
  rw [SimpleGraph.coe_edgeFinset]
  exact edgeSet_fromEdgeSet_of_subset G hE

/-- The actual reserved subgraph on the original vertex type. -/
def reservedGraph : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (reservedEdges G owner pool : Set (Sym2 V))

@[simp] theorem reservedGraph_edgeSet :
    (reservedGraph G owner pool).edgeSet = (reservedEdges G owner pool : Set (Sym2 V)) :=
  edgeSet_fromEdgeSet_of_subset G (reservedEdges_subset G owner pool)

@[simp] theorem reservedGraph_edgeFinset [Fintype (reservedGraph G owner pool).edgeSet] :
    (reservedGraph G owner pool).edgeFinset = reservedEdges G owner pool := by
  apply Finset.coe_injective
  rw [SimpleGraph.coe_edgeFinset, reservedGraph_edgeSet]

theorem reservedGraph_le : reservedGraph G owner pool ≤ G := by
  apply SimpleGraph.edgeFinset_subset_edgeFinset.mp
  rw [reservedGraph_edgeFinset]
  exact reservedEdges_subset G owner pool

/-- Original edges not reserved for any bank. -/
def residualGraph : SimpleGraph V := G \ reservedGraph G owner pool

@[simp] theorem residualGraph_edgeFinset [Fintype G.edgeSet]
    [Fintype (residualGraph G owner pool).edgeSet] :
    (residualGraph G owner pool).edgeFinset = G.edgeFinset \ reservedEdges G owner pool := by
  apply Finset.coe_injective
  rw [SimpleGraph.coe_edgeFinset, Finset.coe_sdiff, SimpleGraph.coe_edgeFinset]
  change (G \ reservedGraph G owner pool).edgeSet = _
  rw [SimpleGraph.edgeSet_sdiff, reservedGraph_edgeSet]
theorem residualGraph_le : residualGraph G owner pool ≤ G := sdiff_le

theorem reserved_residual_disjoint :
    Disjoint (reservedGraph G owner pool) (residualGraph G owner pool) := by
  apply SimpleGraph.disjoint_edgeFinset.mp
  rw [reservedGraph_edgeFinset, residualGraph_edgeFinset]
  exact Finset.disjoint_sdiff

theorem reserved_union_residual_edges [Fintype G.edgeSet]
    [Fintype (residualGraph G owner pool).edgeSet] :
    reservedEdges G owner pool ∪ (residualGraph G owner pool).edgeFinset = G.edgeFinset := by
  rw [residualGraph_edgeFinset]
  exact Finset.union_sdiff_of_subset (reservedEdges_subset G owner pool)

theorem reserved_sup_residual : reservedGraph G owner pool ⊔ residualGraph G owner pool = G := by
  apply SimpleGraph.edgeFinset_inj.mp
  rw [SimpleGraph.edgeFinset_sup, reservedGraph_edgeFinset]
  exact reserved_union_residual_edges G owner pool

theorem original_edge_card_partition [Fintype G.edgeSet]
    [Fintype (residualGraph G owner pool).edgeSet] :
    (∑ u, (bank G owner pool u).card) + (residualGraph G owner pool).edgeFinset.card =
      G.edgeFinset.card := by
  rw [← reservedEdges_card, residualGraph_edgeFinset, Nat.add_comm]
  exact Finset.card_sdiff_add_card_eq_card (reservedEdges_subset G owner pool)

/-- A valid owner really determines an outgoing direction for every original edge. -/
theorem original_edge_owned_direction [Fintype G.edgeSet]
    (owner_mem : ∀ e ∈ G.edgeFinset, owner e ∈ e) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    ∃ v, v ∈ outNeighbors G owner (owner e) ∧ s(owner e, v) = e := by
  obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp (owner_mem e he)
  refine ⟨v, (mem_outNeighbors G owner).mpr ⟨?_, ?_⟩, hv.symm⟩
  · have : s(owner e, v) ∈ G.edgeFinset := hv ▸ he
    simpa using this
  · exact congrArg owner hv.symm

/-- Full pools recover the entire graph whenever the input owner is valid. -/
theorem reservedEdges_univ [Fintype G.edgeSet]
    (owner_mem : ∀ e ∈ G.edgeFinset, owner e ∈ e) :
    reservedEdges G owner (fun _ ↦ Finset.univ) = G.edgeFinset := by
  apply Finset.Subset.antisymm (reservedEdges_subset G owner _)
  intro e he
  obtain ⟨v, hv, heq⟩ := original_edge_owned_direction G owner owner_mem he
  apply (mem_reservedEdges G owner _).mpr
  refine ⟨owner e, (mem_bank G owner (fun _ ↦ Finset.univ)).mpr ?_⟩
  exact ⟨v, (mem_outNeighbors G owner).mp hv |>.1,
    (mem_outNeighbors G owner).mp hv |>.2, Finset.mem_univ _, heq⟩

/- ## Permanent consumption of physical edges -/

/-- Global `used` is arbitrary: it need not be contained in the reserved edges. -/
def usedBank (used : Finset (Sym2 V)) (u : V) : Finset (Sym2 V) :=
  bank G owner pool u ∩ used

def availableBank (used : Finset (Sym2 V)) (u : V) : Finset (Sym2 V) :=
  bank G owner pool u \ used

@[simp] theorem mem_usedBank {used : Finset (Sym2 V)} {u : V} {e : Sym2 V} :
    e ∈ usedBank G owner pool used u ↔ e ∈ bank G owner pool u ∧ e ∈ used :=
  Finset.mem_inter

@[simp] theorem mem_availableBank {used : Finset (Sym2 V)} {u : V} {e : Sym2 V} :
    e ∈ availableBank G owner pool used u ↔ e ∈ bank G owner pool u ∧ e ∉ used :=
  Finset.mem_sdiff

@[simp] theorem mk_mem_availableBank {used : Finset (Sym2 V)} {u v : V} :
    s(u, v) ∈ availableBank G owner pool used u ↔
      G.Adj u v ∧ owner s(u, v) = u ∧ v ∈ pool u ∧ s(u, v) ∉ used := by
  simp only [mem_availableBank, mk_mem_bank, and_assoc]

/-- Fresh terminal candidates, in bijection with the available physical spokes. -/
def availableNeighbors (used : Finset (Sym2 V)) (u : V) : Finset V :=
  (outNeighbors G owner u ∩ pool u).filter fun v ↦ s(u, v) ∉ used

@[simp] theorem mem_availableNeighbors {used : Finset (Sym2 V)} {u v : V} :
    v ∈ availableNeighbors G owner pool used u ↔
      G.Adj u v ∧ owner s(u, v) = u ∧ v ∈ pool u ∧ s(u, v) ∉ used := by
  simp only [availableNeighbors, Finset.mem_filter, Finset.mem_inter, mem_outNeighbors, and_assoc]

theorem availableBank_eq_image (used : Finset (Sym2 V)) (u : V) :
    availableBank G owner pool used u =
      (availableNeighbors G owner pool used u).image (fun v ↦ s(u, v)) := by
  ext e
  simp only [mem_availableBank, mem_bank, Finset.mem_image, mem_availableNeighbors]
  constructor
  · rintro ⟨⟨v, ha, ho, hp, he⟩, hn⟩
    exact ⟨v, ⟨ha, ho, hp, he.symm ▸ hn⟩, he⟩
  · rintro ⟨v, ⟨ha, ho, hp, hn⟩, rfl⟩
    exact ⟨⟨v, ha, ho, hp, rfl⟩, hn⟩

theorem availableNeighbors_card (used : Finset (Sym2 V)) (u : V) :
    (availableNeighbors G owner pool used u).card = (availableBank G owner pool used u).card := by
  rw [availableBank_eq_image, Finset.card_image_of_injective _ (mk_left_injective u)]

theorem availableBank_card (used : Finset (Sym2 V)) (u : V) :
    (availableBank G owner pool used u).card =
      (bank G owner pool u).card - (usedBank G owner pool used u).card := by
  rw [availableBank, Finset.card_sdiff, Finset.inter_comm]
  rfl

theorem availableBank_card_add_usedBank_card (used : Finset (Sym2 V)) (u : V) :
    (availableBank G owner pool used u).card + (usedBank G owner pool used u).card =
      (bank G owner pool u).card :=
  Finset.card_sdiff_add_card_inter _ _

theorem availableBank_card_lower_bound {used : Finset (Sym2 V)} {u : V} {R : ℕ}
    (hused : (usedBank G owner pool used u).card ≤ R) :
    (bank G owner pool u).card - R ≤ (availableBank G owner pool used u).card := by
  rw [availableBank_card]
  omega

/-- A flexible freshness bound, with an explicit allowance for all past use. -/
theorem availableBank_card_ge {used : Finset (Sym2 V)} {u : V} {A R : ℕ}
    (hbank : A + R ≤ (bank G owner pool u).card)
    (hused : (usedBank G owner pool used u).card ≤ R) :
    A ≤ (availableBank G owner pool used u).card := by
  have h := availableBank_card_add_usedBank_card G owner pool used u
  omega

/-- The `8R` initial bank / `R` total consumption calculation in the candidate. -/
theorem seven_mul_le_availableBank_card {used : Finset (Sym2 V)} {u : V} {R : ℕ}
    (hbank : 8 * R ≤ (bank G owner pool u).card)
    (hused : (usedBank G owner pool used u).card ≤ R) :
    7 * R ≤ (availableBank G owner pool used u).card := by
  apply availableBank_card_ge G owner pool (R := R) _ hused
  omega

theorem availableBank_antitone (u : V) :
    Antitone (fun used ↦ availableBank G owner pool used u) := by
  intro used later h e he
  obtain ⟨hb, hn⟩ := (mem_availableBank G owner pool).mp he
  exact (mem_availableBank G owner pool).mpr ⟨hb, fun hx ↦ hn (h hx)⟩

/-- Even after arbitrary later operations, an already used edge cannot return. -/
theorem used_never_available {used later : Finset (Sym2 V)} {e : Sym2 V}
    (h : used ⊆ later) (he : e ∈ used) (u : V) :
    e ∉ availableBank G owner pool later u := by
  intro ha
  exact ((mem_availableBank G owner pool).mp ha).2 (h he)

theorem availableBank_union (used extra : Finset (Sym2 V)) (u : V) :
    availableBank G owner pool (used ∪ extra) u =
      availableBank G owner pool used u \ extra := by
  ext e
  simp only [mem_availableBank, Finset.mem_union, Finset.mem_sdiff, not_or, and_assoc]

theorem usedBank_union (used extra : Finset (Sym2 V)) (u : V) :
    usedBank G owner pool (used ∪ extra) u =
      usedBank G owner pool used u ∪ usedBank G owner pool extra u := by
  ext e
  simp only [mem_usedBank, Finset.mem_union, and_or_left]

theorem availableBank_union_eq_of_disjoint (used extra : Finset (Sym2 V)) (u : V)
    (h : Disjoint (bank G owner pool u) extra) :
    availableBank G owner pool (used ∪ extra) u = availableBank G owner pool used u := by
  rw [availableBank_union]
  exact Finset.sdiff_eq_self_iff_disjoint.mpr (h.mono_left Finset.sdiff_subset)

/-- Spending any subset of another owner's bank leaves this bank unchanged. -/
theorem availableBank_union_other_bank (used extra : Finset (Sym2 V)) {u v : V}
    (huv : u ≠ v) (hextra : extra ⊆ bank G owner pool v) :
    availableBank G owner pool (used ∪ extra) u = availableBank G owner pool used u :=
  availableBank_union_eq_of_disjoint G owner pool used extra u
    ((bank_disjoint G owner pool huv).mono_right hextra)

/-- A terminal occurrence uses the other endpoint's bank, never the terminal's bank. -/
theorem terminal_spoke_not_mem_bank {u v : V} (he : s(u, v) ∈ bank G owner pool u) :
    s(u, v) ∉ bank G owner pool v := by
  have huv : u ≠ v := ((mk_mem_bank G owner pool).mp he).1.ne
  exact Finset.disjoint_left.mp (bank_disjoint G owner pool huv) he

theorem terminal_spoke_available_unchanged (used : Finset (Sym2 V)) {u v : V}
    (he : s(u, v) ∈ bank G owner pool u) :
    availableBank G owner pool (insert s(u, v) used) v = availableBank G owner pool used v :=
  Finset.sdiff_insert_of_notMem (terminal_spoke_not_mem_bank G owner pool he) used

/-- An arbitrary batch is charged only for newly consumed edges of this bank. -/
theorem usedBank_union_card (used extra : Finset (Sym2 V)) (u : V) :
    (usedBank G owner pool (used ∪ extra) u).card =
      (usedBank G owner pool used u).card +
        (availableBank G owner pool used u ∩ extra).card := by
  have hsplit : usedBank G owner pool (used ∪ extra) u =
      usedBank G owner pool used u ∪ (availableBank G owner pool used u ∩ extra) := by
    ext e
    simp only [mem_usedBank, mem_availableBank, Finset.mem_union, Finset.mem_inter]
    tauto
  have hd : Disjoint (usedBank G owner pool used u)
      (availableBank G owner pool used u ∩ extra) := by
    apply Finset.disjoint_left.mpr
    intro e hu ha
    exact ((mem_availableBank G owner pool).mp (Finset.mem_inter.mp ha).1).2
      ((mem_usedBank G owner pool).mp hu).2
  rw [hsplit, Finset.card_union_of_disjoint hd]

theorem availableBank_union_card_add (used extra : Finset (Sym2 V)) (u : V) :
    (availableBank G owner pool (used ∪ extra) u).card +
      (availableBank G owner pool used u ∩ extra).card =
        (availableBank G owner pool used u).card := by
  rw [availableBank_union]
  exact Finset.card_sdiff_add_card_inter _ _

theorem consume_available_card {used extra : Finset (Sym2 V)} {u : V}
    (hextra : extra ⊆ availableBank G owner pool used u) :
    (availableBank G owner pool (used ∪ extra) u).card + extra.card =
      (availableBank G owner pool used u).card := by
  have h := availableBank_union_card_add G owner pool used extra u
  rwa [Finset.inter_eq_right.mpr hextra] at h

theorem biUnion_availableBank (used : Finset (Sym2 V)) :
    Finset.univ.biUnion (availableBank G owner pool used) = reservedEdges G owner pool \ used := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_availableBank,
    Finset.mem_sdiff, mem_reservedEdges, exists_and_right]

theorem biUnion_usedBank (used : Finset (Sym2 V)) :
    Finset.univ.biUnion (usedBank G owner pool used) = reservedEdges G owner pool ∩ used := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_usedBank,
    Finset.mem_inter, mem_reservedEdges, exists_and_right]

theorem availableEdges_card (used : Finset (Sym2 V)) :
    (reservedEdges G owner pool \ used).card =
      ∑ u, (availableBank G owner pool used u).card := by
  rw [← biUnion_availableBank]
  apply Finset.card_biUnion
  intro u _ v _ huv
  exact (bank_disjoint G owner pool huv).mono Finset.sdiff_subset Finset.sdiff_subset

theorem usedEdges_card (used : Finset (Sym2 V)) :
    (reservedEdges G owner pool ∩ used).card = ∑ u, (usedBank G owner pool used u).card := by
  rw [← biUnion_usedBank]
  apply Finset.card_biUnion
  intro u _ v _ huv
  exact (bank_disjoint G owner pool huv).mono Finset.inter_subset_left Finset.inter_subset_left

/-- Owned incident consumption, not all incident consumption, is the correct local charge. -/
theorem usedBank_eq_owned_incident_filter (used : Finset (Sym2 V)) (u : V) :
    usedBank G owner pool used u =
      (reservedEdges G owner pool ∩ used).filter (fun e ↦ u ∈ e ∧ owner e = u) := by
  ext e
  simp only [mem_usedBank, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨hb, hu⟩
    exact ⟨⟨bank_subset_reserved G owner pool u hb, hu⟩,
      incident_of_mem_bank G owner pool hb, owner_eq_of_mem_bank G owner pool hb⟩
  · rintro ⟨⟨hr, hu⟩, _, ho⟩
    exact ⟨(mem_bank_iff_reserved_and_owner G owner pool).mpr ⟨hr, ho⟩, hu⟩

theorem usedBank_card_eq_owned_incident (used : Finset (Sym2 V)) (u : V) :
    (usedBank G owner pool used u).card =
      ((reservedEdges G owner pool ∩ used).filter (fun e ↦ u ∈ e ∧ owner e = u)).card :=
  congrArg Finset.card (usedBank_eq_owned_incident_filter G owner pool used u)

/-- The actual graph remaining in the reserved reservoir after permanent consumption. -/
def availableGraph (used : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet ((reservedEdges G owner pool \ used : Finset (Sym2 V)) : Set (Sym2 V))

@[simp] theorem availableGraph_edgeSet (used : Finset (Sym2 V)) :
    (availableGraph G owner pool used).edgeSet =
      ((reservedEdges G owner pool \ used : Finset (Sym2 V)) : Set (Sym2 V)) :=
  edgeSet_fromEdgeSet_of_subset G (Finset.sdiff_subset.trans (reservedEdges_subset G owner pool))

@[simp] theorem availableGraph_edgeFinset (used : Finset (Sym2 V))
    [Fintype (availableGraph G owner pool used).edgeSet] :
    (availableGraph G owner pool used).edgeFinset = reservedEdges G owner pool \ used := by
  apply Finset.coe_injective
  rw [SimpleGraph.coe_edgeFinset, availableGraph_edgeSet]

theorem availableGraph_le_reserved (used : Finset (Sym2 V)) :
    availableGraph G owner pool used ≤ reservedGraph G owner pool := by
  apply SimpleGraph.edgeFinset_subset_edgeFinset.mp
  rw [availableGraph_edgeFinset, reservedGraph_edgeFinset]
  exact Finset.sdiff_subset

theorem availableGraph_eq_sdiff (used : Finset (Sym2 V)) :
    availableGraph G owner pool used =
      reservedGraph G owner pool \ SimpleGraph.fromEdgeSet (used : Set (Sym2 V)) := by
  simp only [availableGraph, reservedGraph, Finset.coe_sdiff, SimpleGraph.fromEdgeSet_sdiff]

/- ## Reverse orientation of the actual reserved graph -/

/-- The reverse direction is from the sampled terminal `v` to the owner `u`. -/
def reverseRel (v u : V) : Prop :=
  v ∈ pool u ∧ G.Adj u v ∧ owner s(u, v) = u

theorem reverseRel_iff_bank {v u : V} :
    reverseRel G owner pool v u ↔ s(u, v) ∈ bank G owner pool u := by
  simp only [reverseRel, mk_mem_bank]
  tauto

omit [Fintype V] [DecidableEq V] in
theorem reverseRel_irrefl (u : V) : ¬ reverseRel G owner pool u u := by
  intro hu
  exact hu.2.1.ne rfl

theorem reverseRel_asymm {v u : V} (hvu : reverseRel G owner pool v u) :
    ¬ reverseRel G owner pool u v := by
  intro huv
  apply terminal_spoke_not_mem_bank G owner pool ((reverseRel_iff_bank G owner pool).mp hvu)
  rw [Sym2.eq_swap]
  exact (reverseRel_iff_bank G owner pool).mp huv

theorem reverseRel_antisymm {u v : V} (huv : reverseRel G owner pool u v)
    (hvu : reverseRel G owner pool v u) : u = v :=
  False.elim (reverseRel_asymm G owner pool huv hvu)

theorem mk_mem_reservedEdges_iff_reverse {u v : V} :
    s(u, v) ∈ reservedEdges G owner pool ↔
      reverseRel G owner pool u v ∨ reverseRel G owner pool v u := by
  constructor
  · intro he
    obtain ⟨w, hw⟩ := (mem_reservedEdges G owner pool).mp he
    obtain ⟨z, ha, ho, hp, heq⟩ := (mem_bank G owner pool).mp hw
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨hp, ha, ho⟩
    · exact Or.inl ⟨hp, ha, ho⟩
  · intro he
    apply (mem_reservedEdges G owner pool).mpr
    rcases he with huv | hvu
    · refine ⟨v, ?_⟩
      rw [Sym2.eq_swap]
      exact (reverseRel_iff_bank G owner pool).mp huv
    · exact ⟨u, (reverseRel_iff_bank G owner pool).mp hvu⟩

@[simp] theorem reservedGraph_adj_iff_reverse {u v : V} :
    (reservedGraph G owner pool).Adj u v ↔
      reverseRel G owner pool u v ∨ reverseRel G owner pool v u := by
  change (SimpleGraph.fromEdgeSet _).Adj u v ↔ _
  rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, mk_mem_reservedEdges_iff_reverse]
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    rcases h with h | h
    · exact h.2.1.ne.symm
    · exact h.2.1.ne

/-- Every reserved edge has exactly one of the two reverse directions. -/
theorem reservedGraph_adj_iff_unique_direction {u v : V} :
    (reservedGraph G owner pool).Adj u v ↔
      (reverseRel G owner pool u v ∨ reverseRel G owner pool v u) ∧
        ¬ (reverseRel G owner pool u v ∧ reverseRel G owner pool v u) := by
  rw [reservedGraph_adj_iff_reverse]
  exact ⟨fun h ↦ ⟨h, fun hb ↦ reverseRel_asymm G owner pool hb.1 hb.2⟩, And.left⟩

/-- Symmetrizing the reverse relation gives exactly the reserved subgraph. -/
theorem fromRel_reverseRel_eq_reservedGraph :
    SimpleGraph.fromRel (reverseRel G owner pool) = reservedGraph G owner pool := by
  ext u v
  rw [SimpleGraph.fromRel_adj, reservedGraph_adj_iff_reverse]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h
    · exact h.2.1.ne.symm
    · exact h.2.1.ne

/-- Outgoing neighbors in the reversed orientation, indexed by actual original vertices. -/
def reverseOutNeighbors (v : V) : Finset V :=
  Finset.univ.filter (reverseRel G owner pool v)

omit [DecidableEq V] in
@[simp] theorem mem_reverseOutNeighbors {v u : V} :
    u ∈ reverseOutNeighbors G owner pool v ↔
      v ∈ pool u ∧ G.Adj u v ∧ owner s(u, v) = u := by
  simp only [reverseOutNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, reverseRel]

theorem reverseOutNeighbors_card (v : V) :
    (reverseOutNeighbors G owner pool v).card =
      (Finset.univ.filter (fun u ↦ v ∈ pool u ∧ G.Adj u v ∧ owner s(u, v) = u)).card := by
  congr 1
  ext u
  simp only [mem_reverseOutNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The same reverse orientation restricts to the permanently unused reservoir. -/
theorem fromRel_reverse_available_eq (used : Finset (Sym2 V)) :
    SimpleGraph.fromRel (fun v u ↦ reverseRel G owner pool v u ∧ s(v, u) ∉ used) =
      availableGraph G owner pool used := by
  ext u v
  change (u ≠ v ∧ ((reverseRel G owner pool u v ∧ s(u, v) ∉ used) ∨
    (reverseRel G owner pool v u ∧ s(v, u) ∉ used))) ↔
      (SimpleGraph.fromEdgeSet _).Adj u v
  rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_sdiff,
    mk_mem_reservedEdges_iff_reverse, (Sym2.eq_swap : s(v, u) = s(u, v))]
  tauto

end

end OwnedBankGraph

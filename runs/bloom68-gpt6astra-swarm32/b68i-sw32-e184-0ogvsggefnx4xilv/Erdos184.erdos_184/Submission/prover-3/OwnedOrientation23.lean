import FormalConjecturesUtil

/-!
# Half-degree ownership of finite simple graphs

For a finite simple graph, choose an endpoint owner for every undirected edge so that
vertex `v` owns at least `G.degree v / 2` edges (natural-number division). This is a
**half-degree lower bound**, not an exact floor/ceiling balanced orientation.

The proof uses finite Hall matching on the demand slots `Σ v, Fin (G.degree v / 2)`.
The degree-sum formula on the subgraph of edges incident to a vertex set supplies
Hall's inequality. Unmatched edges receive an arbitrary endpoint owner.

* `exists_tail` is the direct tail-function existence theorem.
* `chooseOwnership G : Ownership G` packages a choice and its lower bound.
* `Ownership.owns` / `Ownership.outNeighbors` provide directed-relation and finset APIs.
* `Ownership.ownedEdges` partitions the physical edges into pairwise-disjoint banks.
* `Ownership.spokeBank` restricts a bank to any terminal pool; distinct owners' banks
  remain disjoint even when their terminal pools overlap.
* `exists_neighborSets` is a finset-only existence interface.

No nonemptiness hypothesis is required. Decidable equality and adjacency are exposed
as instances so that the statements compose with user-supplied instances; `classical`
supplies them for any finite simple graph. The construction is noncomputable. This
file is a supporting ownership component, not a proof of the global decomposition.
-/

namespace OwnedOrientation23

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

/-- The degree sum over a vertex set is at most twice the number of edges incident to it. -/
lemma sum_degree_le_twice_card_incident (S : Finset V) :
    (∑ v ∈ S, G.degree v) ≤ 2 * (S.biUnion (fun v => G.incidenceFinset v)).card := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun v w => G.Adj v w ∧ (v ∈ S ∨ w ∈ S)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun v h => G.irrefl h.1⟩ }
  have hdeg (v : V) (hv : v ∈ S) : H.degree v = G.degree v := by
    simp only [SimpleGraph.degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset, H, hv]
  have hedge : H.edgeFinset = S.biUnion (fun v => G.incidenceFinset v) := by
    ext e
    induction e using Sym2.ind with
    | _ v w =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, H,
        Finset.mem_biUnion, SimpleGraph.mem_incidenceFinset,
        SimpleGraph.mk'_mem_incidenceSet_iff]
      aesop
  calc
    (∑ v ∈ S, G.degree v) = ∑ v ∈ S, H.degree v :=
      Finset.sum_congr rfl (fun v hv => (hdeg v hv).symm)
    _ ≤ ∑ v, H.degree v := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
    _ = 2 * (S.biUnion (fun v => G.incidenceFinset v)).card := by rw [hedge]

lemma sum_half_degree_le_card_incident (S : Finset V) :
    (∑ v ∈ S, G.degree v / 2) ≤ (S.biUnion (fun v => G.incidenceFinset v)).card := by
  have hsum : 2 * (∑ v ∈ S, G.degree v / 2) ≤ ∑ v ∈ S, G.degree v := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun v _ => Nat.mul_div_le _ _)
  have := sum_degree_le_twice_card_incident G S
  omega

/-- Hall's theorem with a demand at each vertex: distinct incident edges cover all demand slots. -/
theorem exists_tail_of_demand (d : V → ℕ)
    (hd : ∀ S : Finset V, (∑ v ∈ S, d v) ≤
      (S.biUnion (fun v => G.incidenceFinset v)).card) :
    ∃ tail : G.edgeSet → V,
      (∀ e : G.edgeSet, tail e ∈ (e : Sym2 V)) ∧
      ∀ v, d v ≤ (Finset.univ.filter (fun e => tail e = v)).card := by
  classical
  let Slot := Σ v : V, Fin (d v)
  let t : Slot → Finset (Sym2 V) := fun x => G.incidenceFinset x.1
  have hall : ∀ X : Finset Slot, X.card ≤ (X.biUnion t).card := by
    intro X
    let S : Finset V := X.image Sigma.fst
    have hX : X ⊆ S.sigma (fun v => (Finset.univ : Finset (Fin (d v)))) := by
      intro x hx
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩,
        Finset.mem_univ _⟩
    calc
      X.card ≤ (S.sigma (fun v => (Finset.univ : Finset (Fin (d v))))).card :=
        Finset.card_le_card hX
      _ = ∑ v ∈ S, d v := by simp
      _ ≤ (S.biUnion (fun v => G.incidenceFinset v)).card := hd S
      _ = (X.biUnion t).card := by
        congr 1
        ext e
        simp [S, t]
        aesop
  obtain ⟨f, hfinj, hf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let f' : Slot → G.edgeSet := fun x =>
    ⟨f x, ((G.mem_incidenceFinset x.1 (f x)).mp (hf x)).1⟩
  have hf'inj : Function.Injective f' := by
    intro x y h
    exact hfinj (congrArg Subtype.val h)
  let tail : G.edgeSet → V := fun e =>
    if h : ∃ x, f' x = e then h.choose.1 else e.1.out.1
  have htail (x : Slot) : tail (f' x) = x.1 := by
    dsimp [tail]
    split_ifs with h
    · exact congrArg Sigma.fst (hf'inj h.choose_spec)
    · exact (h ⟨x, rfl⟩).elim
  refine ⟨tail, ?_, ?_⟩
  · intro e
    dsimp [tail]
    split_ifs with h
    · have he : f h.choose = (e : Sym2 V) := congrArg Subtype.val h.choose_spec
      have hm := ((G.mem_incidenceFinset h.choose.1 (f h.choose)).mp (hf h.choose)).2
      simpa only [he] using hm
    · exact Sym2.out_fst_mem _
  · intro v
    let fv : Fin (d v) → G.edgeSet := fun i => f' ⟨v, i⟩
    have hfv : Function.Injective fv := by
      intro i j hij
      exact eq_of_heq (Sigma.mk.inj_iff.mp (hf'inj hij)).2
    have hsub : Finset.univ.image fv ⊆ Finset.univ.filter (fun e => tail e = v) := by
      intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htail ⟨v, i⟩⟩
    calc
      d v = (Finset.univ.image fv).card := by
        rw [Finset.card_image_of_injective _ hfv]
        simp
      _ ≤ (Finset.univ.filter (fun e => tail e = v)).card := Finset.card_le_card hsub

/-- Every finite simple graph has an endpoint owner at each edge and at least
`floor (degree / 2)` owned edges at each vertex. This is not a claim of exact balance. -/
theorem exists_tail :
    ∃ tail : G.edgeSet → V,
      (∀ e : G.edgeSet, tail e ∈ (e : Sym2 V)) ∧
      ∀ v, G.degree v / 2 ≤ (Finset.univ.filter (fun e => tail e = v)).card :=
  exists_tail_of_demand G (fun v => G.degree v / 2)
    (sum_half_degree_le_card_incident G)

/-- A complete edge ownership with the half-degree lower bound. It need not be exactly balanced. -/
structure Ownership where
  tail : G.edgeSet → V
  tail_mem : ∀ e : G.edgeSet, tail e ∈ (e : Sym2 V)
  half_degree_le : ∀ v, G.degree v / 2 ≤ (Finset.univ.filter (fun e => tail e = v)).card

/-- An ownership exists even when the vertex type or the edge set is empty. -/
theorem nonempty_ownership : Nonempty (Ownership G) := by
  obtain ⟨tail, hmem, hcard⟩ := exists_tail G
  exact ⟨⟨tail, hmem, hcard⟩⟩

/-- Fix one half-degree ownership; no assertion of exact floor/ceiling balance is made. -/
noncomputable def chooseOwnership : Ownership G := Classical.choice (nonempty_ownership G)

namespace Ownership

variable {G} (O : Ownership G)

/-- `owns v w` means that the undirected edge `vw` exists and its unique owner is `v`. -/
def owns (v w : V) : Prop :=
  ∃ h : G.Adj v w, O.tail ⟨s(v, w), G.mem_edgeSet.mpr h⟩ = v

lemma owns_adj {v w : V} (h : O.owns v w) : G.Adj v w := h.choose

lemma owns_iff_tail_eq {v w : V} (h : G.Adj v w) :
    O.owns v w ↔ O.tail ⟨s(v, w), G.mem_edgeSet.mpr h⟩ = v := by
  simp only [owns]
  exact ⟨fun h' => h'.choose_spec, fun ht => ⟨h, ht⟩⟩

lemma adj_iff_owns_or_owns (v w : V) :
    G.Adj v w ↔ O.owns v w ∨ O.owns w v := by
  constructor
  · intro h
    have hm := O.tail_mem ⟨s(v, w), G.mem_edgeSet.mpr h⟩
    rcases Sym2.mem_iff.mp hm with hv | hw
    · exact Or.inl ((O.owns_iff_tail_eq h).mpr hv)
    · right
      apply (O.owns_iff_tail_eq h.symm).mpr
      convert hw using 1
      apply congrArg O.tail
      apply Subtype.ext
      exact Sym2.eq_swap
  · rintro (h | h)
    · exact O.owns_adj h
    · exact (O.owns_adj h).symm

lemma owns_asymm {v w : V} (hvw : O.owns v w) : ¬ O.owns w v := by
  intro hwv
  obtain ⟨h, hv⟩ := hvw
  obtain ⟨h', hw⟩ := hwv
  have he : (⟨s(v, w), G.mem_edgeSet.mpr h⟩ : G.edgeSet) =
      ⟨s(w, v), G.mem_edgeSet.mpr h'⟩ := Subtype.ext Sym2.eq_swap
  have : v = w := hv.symm.trans ((congrArg O.tail he).trans hw)
  exact h.ne this

@[simp] lemma not_owns_self (v : V) : ¬ O.owns v v :=
  fun h => G.irrefl (O.owns_adj h)

/-- The outgoing neighbors of a vertex under this ownership. -/
noncomputable def outNeighbors (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (O.owns v)

@[simp] lemma mem_outNeighbors {v w : V} : w ∈ O.outNeighbors v ↔ O.owns v w := by
  simp [outNeighbors]

lemma outNeighbors_subset_neighborFinset (v : V) :
    O.outNeighbors v ⊆ G.neighborFinset v := by
  intro w hw
  exact (G.mem_neighborFinset v w).mpr (O.owns_adj (O.mem_outNeighbors.mp hw))

lemma card_outNeighbors_le_degree (v : V) : (O.outNeighbors v).card ≤ G.degree v := by
  simpa using Finset.card_le_card (O.outNeighbors_subset_neighborFinset v)

lemma not_mem_outNeighbors_of_mem {v w : V} (h : w ∈ O.outNeighbors v) :
    v ∉ O.outNeighbors w := by
  simpa only [mem_outNeighbors] using O.owns_asymm (O.mem_outNeighbors.mp h)

/-- The actual edge-subtype bank owned by a vertex. -/
noncomputable def edgeBank (v : V) : Finset G.edgeSet :=
  Finset.univ.filter (fun e => O.tail e = v)

@[simp] lemma mem_edgeBank {v : V} {e : G.edgeSet} :
    e ∈ O.edgeBank v ↔ O.tail e = v := by simp [edgeBank]

lemma half_degree_le_card_edgeBank (v : V) : G.degree v / 2 ≤ (O.edgeBank v).card :=
  O.half_degree_le v

lemma edgeBank_disjoint {v w : V} (h : v ≠ w) : Disjoint (O.edgeBank v) (O.edgeBank w) := by
  apply Finset.disjoint_left.mpr
  intro e hv hw
  exact h ((O.mem_edgeBank.mp hv).symm.trans (O.mem_edgeBank.mp hw))

lemma biUnion_edgeBank : Finset.univ.biUnion O.edgeBank = Finset.univ := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_edgeBank, iff_true]
  exact ⟨O.tail e, rfl⟩

/-- The same physical bank, with edges viewed as unordered vertex pairs. -/
noncomputable def ownedEdges (v : V) : Finset (Sym2 V) :=
  (O.edgeBank v).image Subtype.val

lemma card_ownedEdges (v : V) : (O.ownedEdges v).card = (O.edgeBank v).card :=
  Finset.card_image_of_injective _ Subtype.val_injective

lemma ownedEdges_subset_edgeFinset (v : V) : O.ownedEdges v ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp he
  exact G.mem_edgeFinset.mpr e.property

lemma ownedEdges_disjoint {v w : V} (h : v ≠ w) :
    Disjoint (O.ownedEdges v) (O.ownedEdges w) := by
  apply Finset.disjoint_left.mpr
  intro e hv hw
  obtain ⟨a, ha, ha'⟩ := Finset.mem_image.mp hv
  obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp hw
  have hab : a = b := Subtype.ext (ha'.trans hb'.symm)
  exact Finset.disjoint_left.mp (O.edgeBank_disjoint h) ha (hab.symm ▸ hb)

lemma ownedEdges_eq_image_outNeighbors (v : V) :
    O.ownedEdges v = (O.outNeighbors v).image (fun w => s(v, w)) := by
  ext e
  constructor
  · intro he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    have hva : v ∈ (a : Sym2 V) := (O.mem_edgeBank.mp ha) ▸ O.tail_mem a
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hva
    have h : G.Adj v w := G.mem_edgeSet.mp (hw ▸ a.property)
    refine Finset.mem_image.mpr ⟨w, O.mem_outNeighbors.mpr ?_, hw.symm⟩
    apply (O.owns_iff_tail_eq h).mpr
    have heq : (⟨s(v, w), G.mem_edgeSet.mpr h⟩ : G.edgeSet) = a := Subtype.ext hw.symm
    rw [heq]
    exact O.mem_edgeBank.mp ha
  · intro he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    have hown := O.mem_outNeighbors.mp hw
    refine Finset.mem_image.mpr ⟨⟨s(v, w), G.mem_edgeSet.mpr (O.owns_adj hown)⟩, ?_, rfl⟩
    exact O.mem_edgeBank.mpr ((O.owns_iff_tail_eq (O.owns_adj hown)).mp hown)

lemma card_outNeighbors_eq_card_edgeBank (v : V) :
    (O.outNeighbors v).card = (O.edgeBank v).card := by
  rw [← O.card_ownedEdges, O.ownedEdges_eq_image_outNeighbors]
  exact (Finset.card_image_of_injective _ (fun _ _ h => Sym2.congr_right.mp h)).symm

lemma half_degree_le_card_outNeighbors (v : V) :
    G.degree v / 2 ≤ (O.outNeighbors v).card := by
  rw [O.card_outNeighbors_eq_card_edgeBank]
  exact O.half_degree_le_card_edgeBank v

lemma card_edgeBank_le_degree (v : V) : (O.edgeBank v).card ≤ G.degree v := by
  rw [← O.card_outNeighbors_eq_card_edgeBank]
  exact O.card_outNeighbors_le_degree v

/-- The owner banks partition the original physical edges. -/
lemma biUnion_ownedEdges : Finset.univ.biUnion O.ownedEdges = G.edgeFinset := by
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp he
    exact O.ownedEdges_subset_edgeFinset v hv
  · intro e he
    let a : G.edgeSet := ⟨e, G.mem_edgeFinset.mp he⟩
    refine Finset.mem_biUnion.mpr ⟨O.tail a, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨a, O.mem_edgeBank.mpr rfl, rfl⟩

lemma owns_iff_mem_ownedEdges (v w : V) : O.owns v w ↔ s(v, w) ∈ O.ownedEdges v := by
  rw [O.ownedEdges_eq_image_outNeighbors]
  simp only [Finset.mem_image, Sym2.congr_right, exists_eq_right, mem_outNeighbors]

/-- Restrict the outgoing bank to an arbitrary set of terminals. The terminal sets
for different owners may overlap; no disjointness of vertex roles is assumed. -/
noncomputable def spokeBank (v : V) (U : Finset V) : Finset (Sym2 V) :=
  (O.outNeighbors v ∩ U).image (fun w => s(v, w))

lemma card_spokeBank (v : V) (U : Finset V) :
    (O.spokeBank v U).card = (O.outNeighbors v ∩ U).card :=
  Finset.card_image_of_injective _ (fun _ _ h => Sym2.congr_right.mp h)

lemma spokeBank_subset_ownedEdges (v : V) (U : Finset V) :
    O.spokeBank v U ⊆ O.ownedEdges v := by
  rw [O.ownedEdges_eq_image_outNeighbors]
  exact Finset.image_subset_image (Finset.inter_subset_left)

lemma spokeBank_subset_edgeFinset (v : V) (U : Finset V) :
    O.spokeBank v U ⊆ G.edgeFinset :=
  (O.spokeBank_subset_ownedEdges v U).trans (O.ownedEdges_subset_edgeFinset v)

/-- Different owners cannot spend the same physical edge, even for overlapping
terminal pools and simultaneous terminal/internal roles. -/
lemma spokeBank_disjoint {v w : V} (h : v ≠ w) (U W : Finset V) :
    Disjoint (O.spokeBank v U) (O.spokeBank w W) :=
  (O.ownedEdges_disjoint h).mono (O.spokeBank_subset_ownedEdges v U)
    (O.spokeBank_subset_ownedEdges w W)

/-- Each original edge is counted exactly once by its outgoing neighbor set. -/
lemma sum_card_outNeighbors : (∑ v, (O.outNeighbors v).card) = G.edgeFinset.card := by
  have hd : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint O.ownedEdges :=
    fun _ _ _ _ h => O.ownedEdges_disjoint h
  calc
    (∑ v, (O.outNeighbors v).card) = ∑ v, (O.ownedEdges v).card := by
      apply Finset.sum_congr rfl
      intro v _
      rw [O.card_ownedEdges, O.card_outNeighbors_eq_card_edgeBank]
    _ = (Finset.univ.biUnion O.ownedEdges).card := (Finset.card_biUnion hd).symm
    _ = G.edgeFinset.card := by rw [O.biUnion_ownedEdges]

end Ownership

/-- A finset-only interface: outgoing neighbors cover each edge in exactly one direction,
satisfy the half-degree bound, and give physically disjoint edge banks. -/
theorem exists_neighborSets :
    ∃ N : V → Finset V,
      (∀ v, N v ⊆ G.neighborFinset v) ∧
      (∀ v, G.degree v / 2 ≤ (N v).card ∧ (N v).card ≤ G.degree v) ∧
      (∀ v w, G.Adj v w ↔ w ∈ N v ∨ v ∈ N w) ∧
      (∀ v w, w ∈ N v → v ∉ N w) ∧
      (∀ v w, v ≠ w → Disjoint ((N v).image (fun z => s(v, z)))
        ((N w).image (fun z => s(w, z)))) := by
  let O := chooseOwnership G
  refine ⟨O.outNeighbors, O.outNeighbors_subset_neighborFinset, ?_, ?_, ?_, ?_⟩
  · intro v
    exact ⟨O.half_degree_le_card_outNeighbors v, O.card_outNeighbors_le_degree v⟩
  · intro v w
    simpa only [Ownership.mem_outNeighbors] using O.adj_iff_owns_or_owns v w
  · intro v w h
    exact O.not_mem_outNeighbors_of_mem h
  · intro v w h
    rw [← O.ownedEdges_eq_image_outNeighbors, ← O.ownedEdges_eq_image_outNeighbors]
    exact O.ownedEdges_disjoint h

end OwnedOrientation23

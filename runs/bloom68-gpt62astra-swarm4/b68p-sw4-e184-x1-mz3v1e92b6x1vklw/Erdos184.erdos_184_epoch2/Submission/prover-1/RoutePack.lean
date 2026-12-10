import Submission.RetireSpec
import Submission.CycleUnion

/-!
# Packing completed return cycles

The cycle and its edge-set formula for an individual job are inputs. Across jobs,
there are three kinds of edges: both ends in `A`, both ends outside `A` and `R`,
or at least one end in `R`. Only disjointness *within* a kind needs to be supplied.
-/

namespace Erdos184.RoutePack

open SimpleGraph

variable {V I J : Type*} {G : SimpleGraph V} {A R : Finset V}

/-- Every edge of a simple connector has an endpoint in the reservoir. If a connector
has an edge it is not nil, so its endpoints differ and its length is at least two.
For the first edge use vertex 1; for every later edge use its initial vertex. -/
theorem connector_edge_touches {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hlen : u ≠ v → 2 ≤ p.length) (hint : ∀ w ∈ p.support, w ≠ u → w ≠ v → w ∈ R)
    {e : Sym2 V} (he : e ∈ p.edgeSet) : ∃ w ∈ e, w ∈ R := by
  obtain ⟨a, b⟩ := e
  obtain ⟨i, hi, h⟩ := p.mk_mem_edges_iff_exists.mp he
  change ∃ w ∈ s(a, b), w ∈ R
  rw [← h]
  have huv : u ≠ v := hp.nil_iff_eq.not.mp (Walk.not_nil_iff_lt_length.mpr (by omega))
  have inside (t : ℕ) (h0 : 0 < t) (ht : t < p.length) : p.getVert t ∈ R :=
    hint _ (p.getVert_mem_support _) (fun h ↦ h0.ne' ((hp.getVert_eq_start_iff ht.le).mp h))
      (fun h ↦ ht.ne ((hp.getVert_eq_end_iff ht.le).mp h))
  cases i with
  | zero => exact ⟨_, Sym2.mem_mk_right .., inside 1 Nat.zero_lt_one (hlen huv)⟩
  | succ i => exact ⟨_, Sym2.mem_mk_left .., inside _ (Nat.succ_pos i) hi⟩

variable {D : I → Finset V} {label : V → I} {x y : J → V}
variable (p : (j : J) → G.Walk (x j) (y j))
variable (d : (j : J) → Retire.Route G D label A R (y j) (x j))

/-- The family installed by the scheduler: one walk for each within-block call. -/
abbrev Connectors := (a : Σ j, Fin ((d j).k + 1)) → G.Walk ((d a.1).entry a.2) ((d a.1).exitPort a.2)

variable (c : Connectors d)

/-- The edge-set expression supplied by per-job cycle assembly. -/
abbrev jobEdges (j : J) : Set (Sym2 V) :=
  (p j).edgeSet ∪ Set.range (d j).edge ∪ (⋃ l, (c ⟨j, l⟩).edgeSet)

/-- Facts about the jobs and the scheduled calls needed *after* cycle assembly.
`Retire.Route` already supplies port exclusion. Block disjointness and simplicity and
positive length of the job paths are used in assembly, not required again here. -/
structure Inputs : Prop where
  disjointAR : Disjoint A R
  pathSupport : ∀ j v, v ∈ (p j).support → v ∈ A
  pathsDisjoint : Pairwise fun i j ↦ Disjoint (p i).edgeSet (p j).edgeSet
  anchorsInjective : Function.Injective (fun a : Σ j, Fin (d j).k ↦ (d a.1).edge a.2)
  connectorPath : ∀ a, (c a).IsPath
  connectorLength : ∀ a, (d a.1).entry a.2 ≠ (d a.1).exitPort a.2 → 2 ≤ (c a).length
  connectorInterior : ∀ a v, v ∈ (c a).support → v ≠ (d a.1).entry a.2 →
    v ≠ (d a.1).exitPort a.2 → v ∈ R
  connectorsDisjoint : Pairwise fun a b ↦ Disjoint (c a).edgeSet (c b).edgeSet

variable {p d c}

private theorem inside_disjoint_anchors (j : J) :
    Disjoint (A : Set V).sym2 (Set.range (d j).edge) := by
  apply Set.disjoint_left.mpr
  rintro _ he ⟨l, rfl⟩
  exact ((d j).src_out l).1 (Set.mk_mem_sym2_iff.mp he).1

private theorem Inputs.avoids_disjoint_connectors (h : Inputs p d c) {S : Set (Sym2 V)}
    (hS : ∀ e ∈ S, ∀ v ∈ e, v ∉ R) (j : J) : Disjoint S (⋃ l, (c ⟨j, l⟩).edgeSet) := by
  apply Set.disjoint_iUnion_right.mpr
  intro l
  apply Set.disjoint_left.mpr
  intro e he hc
  obtain ⟨w, hw, hwR⟩ := connector_edge_touches (h.connectorPath ⟨j, l⟩)
    (h.connectorLength ⟨j, l⟩) (h.connectorInterior ⟨j, l⟩) hc
  exact hS e he w hw hwR

private theorem Inputs.inside_disjoint_connectors (h : Inputs p d c) (j : J) :
    Disjoint (A : Set V).sym2 (⋃ l, (c ⟨j, l⟩).edgeSet) :=
  h.avoids_disjoint_connectors (fun _ he _ hv ↦
    Finset.disjoint_left.mp h.disjointAR (Set.mem_sym2_iff_subset.mp he hv)) j

private theorem Inputs.anchors_disjoint_connectors (h : Inputs p d c) (i j : J) :
    Disjoint (Set.range (d i).edge) (⋃ l, (c ⟨j, l⟩).edgeSet) := by
  apply h.avoids_disjoint_connectors _ j
  rintro _ ⟨l, rfl⟩ v hv
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact ((d i).src_out l).2
  · exact ((d i).dst_out l).2

/-- An inside set can only intersect a completed job on its original job path. -/
theorem Inputs.disjoint_jobEdges (h : Inputs p d c) {S : Set (Sym2 V)} (hS : S ⊆ (A : Set V).sym2)
    (j : J) (hd : Disjoint S (p j).edgeSet) : Disjoint S (jobEdges p d c j) :=
  Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
    ⟨hd, (inside_disjoint_anchors (d := d) j).mono_left hS⟩,
    (h.inside_disjoint_connectors j).mono_left hS⟩

/-- All three sorts of edges remain disjoint across distinct jobs. No vertex-disjointness
of different jobs, or of connectors in different jobs, is required. -/
theorem Inputs.jobEdges_pairwise (h : Inputs p d c) : Pairwise fun i j ↦
    Disjoint (jobEdges p d c i) (jobEdges p d c j) := by
  intro i j hij
  have inside (t : J) : (p t).edgeSet ⊆ (A : Set V).sym2 := fun _ he ↦
    Set.mem_sym2_iff_subset.mpr fun _ hv ↦ h.pathSupport t _ (Walk.mem_support_of_mem_edges he hv)
  have haa : Disjoint (Set.range (d i).edge) (Set.range (d j).edge) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨l, rfl⟩ ⟨m, hm⟩
    exact hij (congrArg Sigma.fst (h.anchorsInjective (a₁ := ⟨i, l⟩) (a₂ := ⟨j, m⟩) hm.symm))
  have hcc : Disjoint (⋃ l, (c ⟨i, l⟩).edgeSet) (⋃ m, (c ⟨j, m⟩).edgeSet) :=
    Set.disjoint_iUnion_left.mpr fun l ↦ Set.disjoint_iUnion_right.mpr fun m ↦
      h.connectorsDisjoint (i := ⟨i, l⟩) (j := ⟨j, m⟩) fun heq ↦ hij (congrArg Sigma.fst heq)
  refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
    ⟨h.disjoint_jobEdges (inside i) j (h.pathsDisjoint hij), ?_⟩, ?_⟩
  · exact Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
      ⟨((inside_disjoint_anchors (d := d) i).mono_left (inside j)).symm, haa⟩,
      h.anchors_disjoint_connectors i j⟩
  · exact Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
      ⟨((h.inside_disjoint_connectors i).mono_left (inside j)).symm,
        (h.anchors_disjoint_connectors j i).symm⟩, hcc⟩

variable {z : J → V} {q : (j : J) → G.Walk (z j) (z j)}

/-- Read disjointness back on the supplied closed walks; the left argument of `Disjoint`
in the second conclusion is the leftover set. -/
theorem Inputs.separate (h : Inputs p d c) (he : ∀ j, (q j).edgeSet = jobEdges p d c j)
    {S : Set (Sym2 V)} (hS : S ⊆ (A : Set V).sym2) (hSp : ∀ j, Disjoint S (p j).edgeSet) :
    (Pairwise fun i j ↦ Disjoint (q i).edgeSet (q j).edgeSet) ∧ ∀ j, Disjoint S (q j).edgeSet := by
  constructor
  · intro i j hij
    simpa only [he] using h.jobEdges_pairwise hij
  · intro j
    rw [he]
    exact h.disjoint_jobEdges hS j (hSp j)

variable [Fintype V] [Fintype J]

/-- Full packing certificate, using a set of leftover edges. The partition equality
already forces the leftover edges to be in `G` with both endpoints in `A`. -/
theorem Inputs.pack_edges (h : Inputs p d c) (S : Set (Sym2 V))
    (hcov : (G.induce (A : Set V)).spanningCoe.edgeSet = S ∪ ⋃ j, (p j).edgeSet)
    (hSp : ∀ j, Disjoint S (p j).edgeSet) (hq : ∀ j, (q j).IsCycle)
    (he : ∀ j, (q j).edgeSet = jobEdges p d c j) :
    (Pairwise fun i j ↦ Disjoint (q i).edgeSet (q j).edgeSet) ∧ (∀ j, Disjoint S (q j).edgeSet) ∧
      ∃ H ≤ G, (G.induce (A : Set V)).spanningCoe ≤ H ∧ H.edgeSet = S ∪ (⋃ j, (q j).edgeSet) ∧
        Packing.P H ≤ S.ncard + Fintype.card J := by
  have hS : S ⊆ (G.induce (A : Set V)).spanningCoe.edgeSet := hcov ▸ Set.subset_union_left
  have hA : (G.induce (A : Set V)).spanningCoe.edgeSet ⊆ (A : Set V).sym2 := by
    apply edgeSet_subset_sym2_iff.mpr
    rw [support_spanningCoe]
    rintro _ ⟨v, _, rfl⟩
    exact v.property
  obtain ⟨hpair, hSq⟩ := h.separate he (hS.trans hA) hSp
  obtain ⟨H, hHG, hE, hcost⟩ := Packing.exists_cover_cycles_and_edges G z q hq hpair S
    (hS.trans (edgeSet_mono (G.spanningCoe_induce_le _)))
  refine ⟨hpair, hSq, H, hHG, edgeSet_subset_edgeSet.mp ?_, hE, hcost⟩
  rw [hcov, hE]
  apply Set.union_subset_union_right _ (Set.iUnion_mono ?_)
  intro j
  rw [he]
  exact Set.subset_union_left.trans Set.subset_union_left

/-- Graph form of the retirement bound, charging each leftover edge and each job once.
No inequality `F ≤ G` or support bound on `F` has to be repeated. -/
theorem Inputs.exists_cover (h : Inputs p d c) (F : SimpleGraph V) [Fintype F.edgeSet]
    (hcov : (G.induce (A : Set V)).spanningCoe.edgeSet = F.edgeSet ∪ ⋃ j, (p j).edgeSet)
    (hFp : ∀ j, Disjoint F.edgeSet (p j).edgeSet) (hq : ∀ j, (q j).IsCycle)
    (he : ∀ j, (q j).edgeSet = jobEdges p d c j) :
    ∃ H ≤ G, (G.induce (A : Set V)).spanningCoe ≤ H ∧
      Packing.P H ≤ F.edgeFinset.card + Fintype.card J := by
  obtain ⟨_, _, H, hHG, hAH, _, hcost⟩ := h.pack_edges F.edgeSet hcov hFp hq he
  exact ⟨H, hHG, hAH, (Set.ncard_eq_toFinset_card' F.edgeSet) ▸ hcost⟩

/-- Set-difference form for a path partition of the induced edges *minus* the singles,
as returned by `Retire.minority_jobs`. Disjointness from the singles needs no extra input. -/
theorem Inputs.exists_cover_of_partition (h : Inputs p d c) (S : Set (Sym2 V))
    (hS : S ⊆ (G.induce (A : Set V)).spanningCoe.edgeSet)
    (hpart : (⋃ j, (p j).edgeSet) = (G.induce (A : Set V)).spanningCoe.edgeSet \ S)
    (hq : ∀ j, (q j).IsCycle) (he : ∀ j, (q j).edgeSet = jobEdges p d c j) :
    ∃ H ≤ G, (G.induce (A : Set V)).spanningCoe ≤ H ∧ Packing.P H ≤ S.ncard + Fintype.card J := by
  have hd (j : J) : Disjoint S (p j).edgeSet :=
    Set.disjoint_sdiff_right.mono_right ((Set.subset_iUnion _ j).trans hpart.le)
  obtain ⟨_, _, H, hHG, hAH, _, hcost⟩ := h.pack_edges S (by rw [hpart, Set.union_sdiff_cancel hS]) hd hq he
  exact ⟨H, hHG, hAH, hcost⟩

end Erdos184.RoutePack

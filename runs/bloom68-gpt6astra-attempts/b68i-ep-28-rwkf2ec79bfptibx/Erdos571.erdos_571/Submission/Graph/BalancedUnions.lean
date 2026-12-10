import Submission.Graph.Core

/-!
# Unions of overlapping rooted copies

The finite sets below count actual host vertices and unordered host edges, not labelled
occurrences. The host need not be finite. Copies are `SimpleGraph.Copy`, so containment is
ordinary subgraph containment, not induced containment.

For a family whose copies agree pointwise on the roots, injectivity excludes every collision
between a nonroot image and a common root image. On inserting a copy, each edge incident to a
new nonroot maps injectively to an edge outside the previous union. Thus balancedness of the
rooted graph accumulates over the union.
-/

namespace Erdos571Proof.RootedGraph

variable (F : RootedGraph) {V ι : Type*} {G : SimpleGraph V}

/-- The root images of one copy. -/
noncomputable def copyRoots (f : SimpleGraph.Copy F.graph G) : Finset V := by
  classical
  exact Finset.univ.image (fun r : Fin F.roots => f (Sum.inl r))

/-- The nonroot images of one copy. -/
noncomputable def copyNonroots (f : SimpleGraph.Copy F.graph G) : Finset V := by
  classical
  exact Finset.univ.image (fun u : Fin F.nonroots => f (Sum.inr u))

/-- All vertex images of one copy, including isolated vertices. -/
noncomputable def copyVertices (f : SimpleGraph.Copy F.graph G) : Finset V := by
  classical
  exact Finset.univ.image f

/-- The unordered edge images of one copy. The edge map is injective. -/
noncomputable def copyEdges (f : SimpleGraph.Copy F.graph G) : Finset (Sym2 V) := by
  classical
  exact F.graph.edgeFinset.map f.toEmbedding.sym2Map

/-- Distinct nonroot images in a finite family of copies. -/
noncomputable def unionNonroots (I : Finset ι) (f : ι → SimpleGraph.Copy F.graph G) :
    Finset V := by
  classical
  exact I.biUnion (F.copyNonroots ∘ f)

/-- Distinct vertex images in a finite family of copies. -/
noncomputable def unionVertices (I : Finset ι) (f : ι → SimpleGraph.Copy F.graph G) :
    Finset V := by
  classical
  exact I.biUnion (F.copyVertices ∘ f)

/-- Distinct unordered edge images in a finite family of copies. -/
noncomputable def unionEdges (I : Finset ι) (f : ι → SimpleGraph.Copy F.graph G) :
    Finset (Sym2 V) := by
  classical
  exact I.biUnion (F.copyEdges ∘ f)

/-- Pointwise root agreement, required only for indices in the given finite family. -/
def CopiesAgreeOnRoots (I : Finset ι) (f : ι → SimpleGraph.Copy F.graph G) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ∀ r : Fin F.roots, f i (Sum.inl r) = f j (Sum.inl r)

/-- The nonroot indices of a copy whose images are outside a given set of host vertices. -/
noncomputable def newNonroots (f : SimpleGraph.Copy F.graph G) (U : Finset V) :
    Finset (Fin F.nonroots) := by
  classical
  exact Finset.univ.filter (fun u => f (Sum.inr u) ∉ U)

@[simp] theorem mem_copyRoots (f : SimpleGraph.Copy F.graph G) (v : V) :
    v ∈ F.copyRoots f ↔ ∃ r : Fin F.roots, f (Sum.inl r) = v := by
  classical
  simp [copyRoots]

@[simp] theorem mem_copyNonroots (f : SimpleGraph.Copy F.graph G) (v : V) :
    v ∈ F.copyNonroots f ↔ ∃ u : Fin F.nonroots, f (Sum.inr u) = v := by
  classical
  simp [copyNonroots]

@[simp] theorem mem_copyVertices (f : SimpleGraph.Copy F.graph G) (v : V) :
    v ∈ F.copyVertices f ↔ ∃ x : F.Vertex, f x = v := by
  classical
  simp [copyVertices]

@[simp] theorem mem_copyEdges (f : SimpleGraph.Copy F.graph G) (e : Sym2 V) :
    e ∈ F.copyEdges f ↔ ∃ a ∈ F.graph.edgeSet, Sym2.map f a = e := by
  classical
  simp [copyEdges, Function.Embedding.sym2Map, SimpleGraph.Copy.toEmbedding]

@[simp] theorem mem_unionNonroots (I : Finset ι) (f : ι → SimpleGraph.Copy F.graph G)
    (v : V) :
    v ∈ F.unionNonroots I f ↔ ∃ i ∈ I, ∃ u : Fin F.nonroots, f i (Sum.inr u) = v := by
  classical
  simp [unionNonroots]

@[simp] theorem mem_unionVertices (I : Finset ι) (f : ι → SimpleGraph.Copy F.graph G)
    (v : V) :
    v ∈ F.unionVertices I f ↔ ∃ i ∈ I, ∃ x : F.Vertex, f i x = v := by
  classical
  simp [unionVertices]

@[simp] theorem mem_unionEdges (I : Finset ι) (f : ι → SimpleGraph.Copy F.graph G)
    (e : Sym2 V) :
    e ∈ F.unionEdges I f ↔ ∃ i ∈ I, ∃ a ∈ F.graph.edgeSet, Sym2.map (f i) a = e := by
  classical
  simp [unionEdges]

@[simp] theorem mem_newNonroots (f : SimpleGraph.Copy F.graph G) (U : Finset V)
    (u : Fin F.nonroots) :
    u ∈ F.newNonroots f U ↔ f (Sum.inr u) ∉ U := by
  classical
  simp [newNonroots]

@[simp] theorem card_copyRoots (f : SimpleGraph.Copy F.graph G) :
    (F.copyRoots f).card = F.roots := by
  classical
  rw [copyRoots, Finset.card_image_of_injective]
  · simp
  · exact f.injective.comp Sum.inl_injective

@[simp] theorem card_copyNonroots (f : SimpleGraph.Copy F.graph G) :
    (F.copyNonroots f).card = F.nonroots := by
  classical
  rw [copyNonroots, Finset.card_image_of_injective]
  · simp
  · exact f.injective.comp Sum.inr_injective

@[simp] theorem card_copyVertices (f : SimpleGraph.Copy F.graph G) :
    (F.copyVertices f).card = F.roots + F.nonroots := by
  classical
  have hinj : Function.Injective (f : F.Vertex → V) := f.injective
  rw [copyVertices, Finset.card_image_of_injective _ hinj]
  simp

@[simp] theorem card_copyEdges (f : SimpleGraph.Copy F.graph G) :
    (F.copyEdges f).card = F.edges := by
  classical
  simp [copyEdges, edges]

/-- Compatibility with Mathlib's embedding of the subtype of actual graph edges. -/
theorem copyEdges_eq_mapEdgeSet [Fintype F.graph.edgeSet] (f : SimpleGraph.Copy F.graph G) :
    F.copyEdges f =
      (Finset.univ.map f.mapEdgeSet).map (Function.Embedding.subtype (· ∈ G.edgeSet)) := by
  classical
  ext e
  simp only [mem_copyEdges, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨f.mapEdgeSet ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a.val, a.property, rfl⟩

/-- In particular every counted edge is an edge of the host. -/
theorem unionEdges_subset_edgeSet (I : Finset ι) (f : ι → SimpleGraph.Copy F.graph G) :
    (↑(F.unionEdges I f) : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨i, _, a, ha, rfl⟩ := (F.mem_unionEdges I f e).mp he
  exact (f i).toHom.map_mem_edgeSet ha

/-- Every endpoint of a counted edge is a counted vertex. -/
theorem mem_unionVertices_of_mem_unionEdges (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) {e : Sym2 V} (he : e ∈ F.unionEdges I f)
    {v : V} (hv : v ∈ e) : v ∈ F.unionVertices I f := by
  obtain ⟨i, hi, a, _, rfl⟩ := (F.mem_unionEdges I f e).mp he
  obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hv
  exact (F.mem_unionVertices I f v).mpr ⟨i, hi, x, hx⟩

theorem unionNonroots_subset_unionVertices (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) :
    F.unionNonroots I f ⊆ F.unionVertices I f := by
  intro v hv
  obtain ⟨i, hi, u, hu⟩ := (F.mem_unionNonroots I f v).mp hv
  exact (F.mem_unionVertices I f v).mpr ⟨i, hi, Sum.inr u, hu⟩

/-- Root agreement and injectivity already exclude nonroot--root collisions. -/
theorem nonroot_ne_common_root (f g : SimpleGraph.Copy F.graph G)
    (hroot : ∀ r : Fin F.roots, f (Sum.inl r) = g (Sum.inl r))
    (u : Fin F.nonroots) (r : Fin F.roots) : f (Sum.inr u) ≠ g (Sum.inl r) := by
  rw [← hroot r]
  intro h
  cases f.injective h

/-- For a further copy sharing the roots, membership of one of its nonroot images in the
old vertex union is equivalent to membership in the old nonroot union. -/
theorem nonroot_mem_unionVertices_iff (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (g : SimpleGraph.Copy F.graph G)
    (hroot : ∀ i ∈ I, ∀ r : Fin F.roots, f i (Sum.inl r) = g (Sum.inl r))
    (u : Fin F.nonroots) :
    g (Sum.inr u) ∈ F.unionVertices I f ↔ g (Sum.inr u) ∈ F.unionNonroots I f := by
  constructor
  · intro h
    obtain ⟨i, hi, x, hx⟩ := (F.mem_unionVertices I f _).mp h
    cases x with
    | inl r =>
        exact False.elim ((F.nonroot_ne_common_root g (f i)
          (fun r => (hroot i hi r).symm) u r) hx.symm)
    | inr w => exact (F.mem_unionNonroots I f _).mpr ⟨i, hi, w, hx⟩
  · intro h
    exact F.unionNonroots_subset_unionVertices I f h

/-- New nonroot images are exactly the image of the new nonroot indices. -/
theorem image_newNonroots [DecidableEq V] (f : SimpleGraph.Copy F.graph G) (U : Finset V) :
    (F.newNonroots f U).image (fun u => f (Sum.inr u)) = F.copyNonroots f \ U := by
  classical
  ext v
  simp only [Finset.mem_image, mem_newNonroots, Finset.mem_sdiff, mem_copyNonroots]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, rfl⟩, hu⟩
  · rintro ⟨⟨u, rfl⟩, hu⟩
    exact ⟨u, hu, rfl⟩

/-- Injectivity identifies the number of new indices with the vertex increment. -/
theorem card_newNonroots [DecidableEq V] (f : SimpleGraph.Copy F.graph G) (U : Finset V) :
    (F.newNonroots f U).card = (F.copyNonroots f \ U).card := by
  classical
  have hinj : Function.Injective (fun u : Fin F.nonroots => f (Sum.inr u)) :=
    f.injective.comp Sum.inr_injective
  rw [← F.image_newNonroots f U, Finset.card_image_of_injective _ hinj]

/-- Every original edge incident to a new nonroot yields a distinct new host edge. -/
theorem map_incidentEdges_newNonroots_subset [DecidableEq V] (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (g : SimpleGraph.Copy F.graph G)
    (hroot : ∀ i ∈ I, ∀ r : Fin F.roots, f i (Sum.inl r) = g (Sum.inl r)) :
    (F.incidentEdges (F.newNonroots g (F.unionNonroots I f))).map g.toEmbedding.sym2Map ⊆
      F.copyEdges g \ F.unionEdges I f := by
  classical
  intro e he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨ha, u, hu, hua⟩ := Finset.mem_filter.mp ha
  apply Finset.mem_sdiff.mpr
  constructor
  · exact (F.mem_copyEdges g _).mpr ⟨a, SimpleGraph.mem_edgeFinset.mp ha, rfl⟩
  · intro he
    have hv : g (Sum.inr u) ∈ F.unionVertices I f :=
      F.mem_unionVertices_of_mem_unionEdges I f he (Sym2.mem_map.mpr ⟨_, hua, rfl⟩)
    exact (F.mem_newNonroots g _ u).mp hu
      ((F.nonroot_mem_unionVertices_iff I f g hroot u).mp hv)

/-- The edge increment dominates the incident-edge count used in balancedness. -/
theorem card_incidentEdges_newNonroots_le [DecidableEq V] (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (g : SimpleGraph.Copy F.graph G)
    (hroot : ∀ i ∈ I, ∀ r : Fin F.roots, f i (Sum.inl r) = g (Sum.inl r)) :
    (F.incidentEdges (F.newNonroots g (F.unionNonroots I f))).card ≤
      (F.copyEdges g \ F.unionEdges I f).card := by
  simpa only [Finset.card_map] using
    Finset.card_le_card (F.map_incidentEdges_newNonroots_subset I f g hroot)

@[simp] theorem unionNonroots_empty (f : ι → SimpleGraph.Copy F.graph G) :
    F.unionNonroots ∅ f = ∅ := by
  classical
  simp [unionNonroots]

@[simp] theorem unionVertices_empty (f : ι → SimpleGraph.Copy F.graph G) :
    F.unionVertices ∅ f = ∅ := by
  classical
  simp [unionVertices]

@[simp] theorem unionEdges_empty (f : ι → SimpleGraph.Copy F.graph G) :
    F.unionEdges ∅ f = ∅ := by
  classical
  simp [unionEdges]

@[simp] theorem unionNonroots_insert [DecidableEq ι] [DecidableEq V] (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (i : ι) :
    F.unionNonroots (insert i I) f = F.copyNonroots (f i) ∪ F.unionNonroots I f := by
  classical
  ext v
  simp [unionNonroots]

@[simp] theorem unionVertices_insert [DecidableEq ι] [DecidableEq V] (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (i : ι) :
    F.unionVertices (insert i I) f = F.copyVertices (f i) ∪ F.unionVertices I f := by
  classical
  ext v
  simp [unionVertices]

@[simp] theorem unionEdges_insert [DecidableEq ι] [DecidableEq V] (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (i : ι) :
    F.unionEdges (insert i I) f = F.copyEdges (f i) ∪ F.unionEdges I f := by
  classical
  ext e
  simp [unionEdges]

/-- An exact vertex-increment formula; no disjointness of different copies is assumed. -/
theorem card_unionNonroots_insert [DecidableEq ι] (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (i : ι) :
    (F.unionNonroots (insert i I) f).card = (F.unionNonroots I f).card +
      (F.newNonroots (f i) (F.unionNonroots I f)).card := by
  classical
  rw [F.unionNonroots_insert, F.card_newNonroots, Nat.add_comm, Finset.card_sdiff_add_card]

/-- An exact edge-increment formula. -/
theorem card_unionEdges_insert [DecidableEq ι] [DecidableEq V] (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (i : ι) :
    (F.unionEdges (insert i I) f).card = (F.unionEdges I f).card +
      (F.copyEdges (f i) \ F.unionEdges I f).card := by
  classical
  rw [F.unionEdges_insert, Nat.add_comm, Finset.card_sdiff_add_card]

/-- Root agreement is inherited by a subfamily. -/
theorem CopiesAgreeOnRoots.mono {I J : Finset ι}
    {f : ι → SimpleGraph.Copy F.graph G} (hroot : F.CopiesAgreeOnRoots I f)
    (hJI : J ⊆ I) : F.CopiesAgreeOnRoots J f :=
  fun i hi j hj r => hroot i (hJI hi) j (hJI hj) r

/-- Extending one fixed root placement implies pairwise root agreement. No extra
injectivity assumption on that placement is needed. -/
theorem copiesAgreeOnRoots_of_fixed (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (w : Fin F.roots → V)
    (hroot : ∀ i ∈ I, ∀ r : Fin F.roots, f i (Sum.inl r) = w r) :
    F.CopiesAgreeOnRoots I f :=
  fun i hi j hj r => (hroot i hi r).trans (hroot j hj r).symm

/-- **Balanced unions:** the union of any finite family of injective copies sharing
all roots has at least the original rooted density. Counts are distinct host images.
The empty family, repeated copies, and arbitrary overlap of nonroot images are allowed.
Neither finiteness of the host nor positivity of the graph parameters is needed. -/
theorem balanced_union (hF : F.Balanced) (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (hroot : F.CopiesAgreeOnRoots I f) :
    F.edges * (F.unionNonroots I f).card ≤ F.nonroots * (F.unionEdges I f).card := by
  classical
  revert hroot
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I _ ih =>
      intro hroot
      have hI : F.CopiesAgreeOnRoots I f :=
        hroot.mono F (Finset.subset_insert i I)
      have hnewroot : ∀ j ∈ I, ∀ r : Fin F.roots,
          f j (Sum.inl r) = f i (Sum.inl r) :=
        fun j hj r => hroot j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self i I) r
      have hnew := (hF (F.newNonroots (f i) (F.unionNonroots I f))).trans
        (Nat.mul_le_mul_left F.nonroots
          (F.card_incidentEdges_newNonroots_le I f (f i) hnewroot))
      calc
        F.edges * (F.unionNonroots (insert i I) f).card =
            F.edges * (F.unionNonroots I f).card +
              F.edges * (F.newNonroots (f i) (F.unionNonroots I f)).card := by
          rw [F.card_unionNonroots_insert, Nat.mul_add]
        _ ≤ F.nonroots * (F.unionEdges I f).card +
              F.nonroots * (F.copyEdges (f i) \ F.unionEdges I f).card :=
          Nat.add_le_add (ih hI) hnew
        _ = F.nonroots * (F.unionEdges (insert i I) f).card := by
          rw [F.card_unionEdges_insert, Nat.mul_add]

/-- A fixed-root-placement version of `balanced_union`. -/
theorem balanced_union_of_fixed_roots (hF : F.Balanced) (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (w : Fin F.roots → V)
    (hroot : ∀ i ∈ I, ∀ r : Fin F.roots, f i (Sum.inl r) = w r) :
    F.edges * (F.unionNonroots I f).card ≤ F.nonroots * (F.unionEdges I f).card :=
  F.balanced_union hF I f (F.copiesAgreeOnRoots_of_fixed I f w hroot)

/-- Overlap can only reduce the total number of edges. Root agreement is not needed. -/
theorem card_unionEdges_le (I : Finset ι) (f : ι → SimpleGraph.Copy F.graph G) :
    (F.unionEdges I f).card ≤ I.card * F.edges := by
  classical
  calc
    (F.unionEdges I f).card ≤ ∑ i ∈ I, (F.copyEdges (f i)).card :=
      Finset.card_biUnion_le
    _ = I.card * F.edges := by simp

/-- The corresponding elementary upper bound for distinct nonroots. -/
theorem card_unionNonroots_le (I : Finset ι) (f : ι → SimpleGraph.Copy F.graph G) :
    (F.unionNonroots I f).card ≤ I.card * F.nonroots := by
  classical
  calc
    (F.unionNonroots I f).card ≤ ∑ i ∈ I, (F.copyNonroots (f i)).card :=
      Finset.card_biUnion_le
    _ = I.card * F.nonroots := by simp

/-- For a nonempty family, choose any copy to present the common root images. -/
theorem unionVertices_eq_roots_unionNonroots [DecidableEq V] (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (hroot : F.CopiesAgreeOnRoots I f)
    {i : ι} (hi : i ∈ I) :
    F.unionVertices I f = F.copyRoots (f i) ∪ F.unionNonroots I f := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨j, hj, x, hx⟩ := (F.mem_unionVertices I f v).mp hv
    cases x with
    | inl r =>
        exact Finset.mem_union_left _ ((F.mem_copyRoots (f i) v).mpr
          ⟨r, (hroot j hj i hi r).symm.trans hx⟩)
    | inr u =>
        exact Finset.mem_union_right _ ((F.mem_unionNonroots I f v).mpr ⟨j, hj, u, hx⟩)
  · intro hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨r, hr⟩ := (F.mem_copyRoots (f i) v).mp hv
      exact (F.mem_unionVertices I f v).mpr ⟨i, hi, Sum.inl r, hr⟩
    · exact F.unionNonroots_subset_unionVertices I f hv

/-- Common roots are disjoint from the entire union of nonroot images, not merely
from the nonroots in the same labelled copy. -/
theorem disjoint_copyRoots_unionNonroots (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (hroot : F.CopiesAgreeOnRoots I f)
    {i : ι} (hi : i ∈ I) :
    Disjoint (F.copyRoots (f i)) (F.unionNonroots I f) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hvroot hvnonroot
  obtain ⟨r, hr⟩ := (F.mem_copyRoots (f i) v).mp hvroot
  obtain ⟨j, hj, u, hu⟩ := (F.mem_unionNonroots I f v).mp hvnonroot
  exact (F.nonroot_ne_common_root (f j) (f i) (hroot j hj i hi) u r) (hu.trans hr.symm)

/-- Exact vertex count for a nonempty family with common roots. -/
theorem card_unionVertices_eq (I : Finset ι) (f : ι → SimpleGraph.Copy F.graph G)
    (hroot : F.CopiesAgreeOnRoots I f) (hI : I.Nonempty) :
    (F.unionVertices I f).card = F.roots + (F.unionNonroots I f).card := by
  classical
  obtain ⟨i, hi⟩ := hI
  rw [F.unionVertices_eq_roots_unionNonroots I f hroot hi,
    Finset.card_union_of_disjoint (F.disjoint_copyRoots_unionNonroots I f hroot hi),
    F.card_copyRoots]

/-- The bound also holds for the empty family. -/
theorem card_unionVertices_le (I : Finset ι) (f : ι → SimpleGraph.Copy F.graph G)
    (hroot : F.CopiesAgreeOnRoots I f) :
    (F.unionVertices I f).card ≤ F.roots + (F.unionNonroots I f).card := by
  by_cases hI : I.Nonempty
  · exact (F.card_unionVertices_eq I f hroot hI).le
  · have hI : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    simp [hI]

/-- The three finite-union estimates used in the generic-coefficient argument. -/
theorem balanced_union_counts (hF : F.Balanced) (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (hroot : F.CopiesAgreeOnRoots I f) :
    F.edges * (F.unionNonroots I f).card ≤ F.nonroots * (F.unionEdges I f).card ∧
      (F.unionEdges I f).card ≤ I.card * F.edges ∧
      (F.unionVertices I f).card ≤ F.roots + (F.unionNonroots I f).card :=
  ⟨F.balanced_union hF I f hroot, F.card_unionEdges_le I f,
    F.card_unionVertices_le I f hroot⟩

/-- Specialization to an ordered `s`-tuple of labelled copies. -/
theorem balanced_union_counts_fin (hF : F.Balanced) {s : ℕ}
    (f : Fin s → SimpleGraph.Copy F.graph G)
    (hroot : ∀ i j : Fin s, ∀ r : Fin F.roots, f i (Sum.inl r) = f j (Sum.inl r)) :
    F.edges * (F.unionNonroots Finset.univ f).card ≤
        F.nonroots * (F.unionEdges Finset.univ f).card ∧
      (F.unionEdges Finset.univ f).card ≤ s * F.edges ∧
      (F.unionVertices Finset.univ f).card ≤
        F.roots + (F.unionNonroots Finset.univ f).card := by
  simpa using F.balanced_union_counts hF Finset.univ f (fun i _ j _ r => hroot i j r)

/-- The distinct scalar values among the coordinates of all union vertices. This is
an actual finite generating set for any field generated by those coordinates. -/
noncomputable def unionCoordinates {K κ : Type*} [Fintype κ] (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (coord : V → κ → K) : Finset K := by
  classical
  exact ((F.unionVertices I f).product Finset.univ).image (fun p => coord p.1 p.2)

@[simp] theorem mem_unionCoordinates {K κ : Type*} [Fintype κ] (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (coord : V → κ → K) (z : K) :
    z ∈ F.unionCoordinates I f coord ↔ ∃ v ∈ F.unionVertices I f, ∃ c : κ, coord v c = z := by
  classical
  simp [unionCoordinates, Finset.mem_product]

/-- Counting coordinate occurrences already bounds the number of distinct generators. -/
theorem card_unionCoordinates_le_vertices {K κ : Type*} [Fintype κ] (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (coord : V → κ → K) :
    (F.unionCoordinates I f coord).card ≤ Fintype.card κ * (F.unionVertices I f).card := by
  classical
  calc
    (F.unionCoordinates I f coord).card ≤
        ((F.unionVertices I f).product (Finset.univ : Finset κ)).card := Finset.card_image_le
    _ = Fintype.card κ * (F.unionVertices I f).card := by simp [Nat.mul_comm]

/-- In particular `b` coordinates per vertex need at most `b * (roots + v)` generators.
No field or algebra assumptions are needed for this combinatorial estimate. -/
theorem card_unionCoordinates_le {K κ : Type*} [Fintype κ] (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (coord : V → κ → K)
    (hroot : F.CopiesAgreeOnRoots I f) :
    (F.unionCoordinates I f coord).card ≤
      Fintype.card κ * (F.roots + (F.unionNonroots I f).card) :=
  (F.card_unionCoordinates_le_vertices I f coord).trans
    (Nat.mul_le_mul_left _ (F.card_unionVertices_le I f hroot))

/-- The equality partition of labelled nonroot occurrences. An index is restricted to
`I` before forming the partition, so no finiteness assumption on the ambient index type
is needed. -/
def nonrootOverlap (I : Finset ι) (f : ι → SimpleGraph.Copy F.graph G) :
    Setoid (↥I × Fin F.nonroots) :=
  Setoid.ker (fun p => f p.1.val (Sum.inr p.2))

@[simp] theorem nonrootOverlap_rel_iff (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (p q : ↥I × Fin F.nonroots) :
    (F.nonrootOverlap I f).r p q ↔
      f p.1.val (Sum.inr p.2) = f q.1.val (Sum.inr q.2) := Iff.rfl

/-- A valid overlap partition never identifies two different nonroots of one copy. -/
@[simp] theorem nonrootOverlap_same_copy (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (i : I) (u v : Fin F.nonroots) :
    (F.nonrootOverlap I f).r (i, u) (i, v) ↔ u = v := by
  constructor
  · intro h
    exact Sum.inr_injective ((f i.val).injective h)
  · rintro rfl
    rfl

/-- The classes of the equality partition are precisely the distinct nonroot images. -/
noncomputable def nonrootOverlapEquivUnion (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) :
    Quotient (F.nonrootOverlap I f) ≃ ↥(F.unionNonroots I f) := by
  refine (Setoid.quotientKerEquivRange
    (fun p : ↥I × Fin F.nonroots => f p.1.val (Sum.inr p.2))).trans (Equiv.setCongr ?_)
  ext v
  constructor
  · rintro ⟨⟨i, u⟩, hv⟩
    exact (F.mem_unionNonroots I f v).mpr ⟨i.val, i.property, u, hv⟩
  · intro hv
    obtain ⟨i, hi, u, hu⟩ := (F.mem_unionNonroots I f v).mp hv
    exact ⟨(⟨i, hi⟩, u), hu⟩

/-- Thus the parameter `v` may equivalently be counted by equality classes. -/
theorem card_nonrootOverlap (I : Finset ι) (f : ι → SimpleGraph.Copy F.graph G) :
    Nat.card (Quotient (F.nonrootOverlap I f)) = (F.unionNonroots I f).card := by
  classical
  rw [Nat.card_congr (F.nonrootOverlapEquivUnion I f), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- The number of distinct nonroots depends only on the overlap partition, even when
two realizations use different host graphs. -/
theorem card_unionNonroots_eq_of_overlap_eq {W : Type*} {H : SimpleGraph W} (I : Finset ι)
    (f : ι → SimpleGraph.Copy F.graph G) (g : ι → SimpleGraph.Copy F.graph H)
    (h : F.nonrootOverlap I f = F.nonrootOverlap I g) :
    (F.unionNonroots I f).card = (F.unionNonroots I g).card := by
  rw [← F.card_nonrootOverlap I f, ← F.card_nonrootOverlap I g, h]

end Erdos571Proof.RootedGraph

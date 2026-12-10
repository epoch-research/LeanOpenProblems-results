import FormalConjecturesUtil

/-!
# Finite physical-edge ledgers and final decomposition assembly

This module contains no decomposition-existence hypothesis disguised as an axiom.
It converts explicit finite output families, local decompositions on their actual
vertex supports, and one residual decomposition into `SimpleGraph.IsDecomposition`.
The families may overlap arbitrarily in vertices.  Only their ORIGINAL edges must
be disjoint.  No spanning connectedness or spanning regularity is required.

The only import is the project's mathematical library.  In particular this file
neither imports nor changes `Submission.Spec`.
-/

open SimpleGraph

namespace GlobalDecomposition26

variable {V W ι : Type*} [Fintype V] {G : SimpleGraph V}

open scoped Classical in
/-- The allowed piece property, with exactly the convention in the target:
connected and 2-regular on its own vertex type, or exactly one edge. -/
def Good (H : SimpleGraph V) : Prop :=
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

open scoped Classical in
/-- The physical original edges of a subgraph; vertices are not copied. -/
noncomputable def edges (H : G.Subgraph) : Finset (Sym2 V) := H.edgeSet.toFinset

open scoped Classical in
@[simp] theorem mem_edges (H : G.Subgraph) (e : Sym2 V) :
    e ∈ edges H ↔ e ∈ H.edgeSet := Set.mem_toFinset

open scoped Classical in
@[simp] theorem coe_edges (H : G.Subgraph) :
    (edges H : Set (Sym2 V)) = H.edgeSet := Set.coe_toFinset _

open scoped Classical in
omit [Fintype V] in
/-- Passing to the actual vertex subtype does not change the number of edges. -/
theorem coe_edgeSet_ncard (H : G.Subgraph) : H.coe.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← H.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective)]

open scoped Classical in
@[simp] theorem edges_card (H : G.Subgraph) :
    (edges H).card = H.coe.edgeFinset.card := by
  simp only [edges, edgeFinset, ← Set.ncard_eq_toFinset_card', coe_edgeSet_ncard]

open scoped Classical in
theorem edges_subset (H : G.Subgraph) : edges H ⊆ G.edgeFinset := by
  intro e he
  exact mem_edgeFinset.mpr (H.edgeSet_subset (mem_edges H e |>.mp he))

open scoped Classical in
/-- The exact union of physical edges output by a finite family. -/
noncomputable def footprint (D : Finset G.Subgraph) : Finset (Sym2 V) :=
  D.biUnion edges

open scoped Classical in
@[simp] theorem mem_footprint (D : Finset G.Subgraph) (e : Sym2 V) :
    e ∈ footprint D ↔ ∃ H ∈ D, e ∈ H.edgeSet := by
  simp [footprint]

open scoped Classical in
@[simp] theorem coe_footprint (D : Finset G.Subgraph) :
    (footprint D : Set (Sym2 V)) = ⋃ H ∈ D, H.edgeSet := by
  ext e
  simp

open scoped Classical in
theorem footprint_subset (D : Finset G.Subgraph) : footprint D ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨H, _, heH⟩ := (mem_footprint D e).mp he
  exact mem_edgeFinset.mpr (H.edgeSet_subset heH)

open scoped Classical in
@[simp] theorem footprint_empty : footprint (∅ : Finset G.Subgraph) = ∅ := by
  simp [footprint]

open scoped Classical in
@[simp] theorem footprint_union (D E : Finset G.Subgraph) :
    footprint (D ∪ E) = footprint D ∪ footprint E := by
  ext e
  simp only [mem_footprint, Finset.mem_union]
  aesop

open scoped Classical in
@[simp] theorem footprint_biUnion (I : Finset ι) (D : ι → Finset G.Subgraph) :
    footprint (I.biUnion D) = I.biUnion (fun i => footprint (D i)) := by
  ext e
  simp only [mem_footprint, Finset.mem_biUnion]
  aesop

open scoped Classical in
/-- Finite physical-edge coverage is exactly the coverage in `IsDecomposition`. -/
theorem isDecomposition_iff (D : Finset G.Subgraph) :
    IsDecomposition G D ↔
      Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet ∧
      footprint D = G.edgeFinset := by
  constructor
  · rintro ⟨hd, hc⟩
    refine ⟨hd, Finset.coe_injective ?_⟩
    simpa only [coe_footprint, coe_edgeFinset] using hc
  · rintro ⟨hd, hc⟩
    refine ⟨hd, ?_⟩
    simpa only [coe_footprint, coe_edgeFinset] using congrArg (fun S : Finset (Sym2 V) => (S : Set (Sym2 V))) hc

open scoped Classical in
/-- A local family cannot contain two occurrences of any original edge. -/
theorem pairwise_edges_iff (D : Finset G.Subgraph) :
    Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet ↔
      Set.PairwiseDisjoint (D : Set G.Subgraph) edges := by
  constructor
  · intro h H hH K hK hne
    apply Finset.disjoint_coe.mp
    simpa only [coe_edges] using h hH hK hne
  · intro h H hH K hK hne
    have hd := Finset.disjoint_coe.mpr (h hH hK hne)
    simpa only [coe_edges] using hd

open scoped Classical in
/-- Exact edge-count accounting for a pairwise edge-disjoint output family. -/
theorem footprint_card (D : Finset G.Subgraph)
    (hD : Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet) :
    (footprint D).card = ∑ H ∈ D, H.coe.edgeFinset.card := by
  rw [footprint, Finset.card_biUnion ((pairwise_edges_iff D).mp hD)]
  simp only [edges_card]

open scoped Classical in
/-- The same allowed-piece property is preserved by an injective graph map.
This uses Mathlib's `Copy.isoSubgraphMap`, not an identification of vertex roles. -/
theorem good_map [Fintype W] {H : SimpleGraph W} (f : H.Copy G)
    {K : H.Subgraph} (hK : Good K.coe) : Good (K.map f.toHom).coe := by
  let e := f.isoSubgraphMap K
  rcases hK with hK | hK
  · refine Or.inl ⟨e.connected_iff.mp hK.1, ?_⟩
    intro v
    obtain ⟨u, rfl⟩ := e.surjective v
    rw [e.degree_eq]
    simpa only [degree, neighborFinset, ← Set.ncard_eq_toFinset_card'] using hK.2 u
  · right
    simp only [edgeFinset, ← Set.ncard_eq_toFinset_card', coe_edgeSet_ncard] at hK ⊢
    rw [Subgraph.edgeSet_map, Set.ncard_image_of_injective _
      (Sym2.map.injective f.injective)]
    exact hK

open scoped Classical in
/-- Every permitted piece has a physical edge.  In particular two disjoint
edge buckets cannot silently identify a permitted piece in a Finset union. -/
theorem edges_nonempty_of_good {H : G.Subgraph} (hH : Good H.coe) :
    (edges H).Nonempty := by
  rcases hH with hH | hH
  · let v : H.verts := Classical.choice hH.1.nonempty
    have hd' : H.coe.degree v = 2 := by
      simpa only [degree, neighborFinset, ← Set.ncard_eq_toFinset_card'] using hH.2 v
    have hd : 0 < H.coe.degree v := by rw [hd']; decide
    obtain ⟨w, hvw⟩ := (H.coe.degree_pos_iff_exists_adj v).mp hd
    exact ⟨s(v.val, w.val), (mem_edges H _).mpr hvw⟩
  · apply Finset.card_pos.mp
    have hc : (edges H).card = 1 := by
      simpa only [edges, edgeFinset, ← Set.ncard_eq_toFinset_card', coe_edgeSet_ncard] using hH
    omega

open scoped Classical in
/-- All original edges of a member lie in the family's footprint. -/
theorem edges_subset_footprint {D : Finset G.Subgraph} {H : G.Subgraph} (hH : H ∈ D) :
    edges H ⊆ footprint D := by
  intro e he
  exact (mem_footprint D e).mpr ⟨H, hH, (mem_edges H e).mp he⟩

open scoped Classical in
/-- Glue arbitrarily many locally disjoint families.  The only compatibility
assumption is disjointness of their physical footprints, not of their supports. -/
theorem pairwise_biUnion (I : Finset ι) (D : ι → Finset G.Subgraph)
    (hlocal : ∀ i ∈ I, Set.PairwiseDisjoint (D i : Set G.Subgraph) Subgraph.edgeSet)
    (hcross : Set.PairwiseDisjoint (I : Set ι) (fun i => footprint (D i))) :
    Set.PairwiseDisjoint (I.biUnion D : Set G.Subgraph) Subgraph.edgeSet := by
  intro H hH K hK hne
  obtain ⟨i, hi, hHi⟩ := Finset.mem_biUnion.mp hH
  obtain ⟨j, hj, hKj⟩ := Finset.mem_biUnion.mp hK
  by_cases hij : i = j
  · subst j
    exact hlocal i hi hHi hKj hne
  · have hd := (hcross hi hj hij).mono
      (edges_subset_footprint hHi) (edges_subset_footprint hKj)
    simpa only [coe_edges] using Finset.disjoint_coe.mpr hd

open scoped Classical in
/-- Indexed finite edge ledgers give the actual graph decomposition, not merely
a partition of a copied graph or a collection of walks. -/
theorem isDecomposition_biUnion (I : Finset ι) (D : ι → Finset G.Subgraph)
    (hlocal : ∀ i ∈ I, Set.PairwiseDisjoint (D i : Set G.Subgraph) Subgraph.edgeSet)
    (hcross : Set.PairwiseDisjoint (I : Set ι) (fun i => footprint (D i)))
    (hcover : I.biUnion (fun i => footprint (D i)) = G.edgeFinset) :
    IsDecomposition G (I.biUnion D) := by
  apply (isDecomposition_iff _).mpr
  exact ⟨pairwise_biUnion I D hlocal hcross, (footprint_biUnion I D).trans hcover⟩

open scoped Classical in
omit [Fintype V] in
/-- The piece-count upper bound needs no nonemptiness hypothesis at all. -/
theorem biUnion_card_le (I : Finset ι) (D : ι → Finset G.Subgraph) :
    (I.biUnion D).card ≤ ∑ i ∈ I, (D i).card := Finset.card_biUnion_le

open scoped Classical in
/-- If every piece contains an edge, disjoint physical footprints also make the
Finset families disjoint.  Empty pieces are the only possible obstruction. -/
theorem families_disjoint (I : Finset ι) (D : ι → Finset G.Subgraph)
    (hcross : Set.PairwiseDisjoint (I : Set ι) (fun i => footprint (D i)))
    (hnonempty : ∀ i ∈ I, ∀ H ∈ D i, (edges H).Nonempty) :
    Set.PairwiseDisjoint (I : Set ι) D := by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro H hHi hHj
  obtain ⟨e, he⟩ := hnonempty i hi H hHi
  exact Finset.disjoint_left.mp (hcross hi hj hij)
    (edges_subset_footprint hHi he) (edges_subset_footprint hHj he)

open scoped Classical in
/-- Exact output-piece accounting, including coincident vertex supports. -/
theorem biUnion_card_eq (I : Finset ι) (D : ι → Finset G.Subgraph)
    (hcross : Set.PairwiseDisjoint (I : Set ι) (fun i => footprint (D i)))
    (hnonempty : ∀ i ∈ I, ∀ H ∈ D i, (edges H).Nonempty) :
    (I.biUnion D).card = ∑ i ∈ I, (D i).card :=
  Finset.card_biUnion (families_disjoint I D hcross hnonempty)

open scoped Classical in
/-- Useful specialization: genuine cycles/single edges have exactly the sum
of their local counts, even when vertices participate in many ledgers. -/
theorem biUnion_card_eq_of_good (I : Finset ι) (D : ι → Finset G.Subgraph)
    (hcross : Set.PairwiseDisjoint (I : Set ι) (fun i => footprint (D i)))
    (hgood : ∀ i ∈ I, ∀ H ∈ D i, Good H.coe) :
    (I.biUnion D).card = ∑ i ∈ I, (D i).card :=
  biUnion_card_eq I D hcross (fun i hi H hH => edges_nonempty_of_good (hgood i hi H hH))

/- ## Refinement on the actual vertex support -/

open scoped Classical in
/-- A decomposition of `H.coe`, pushed into the original graph by Mathlib's
native inclusion.  This preserves the piece's own vertices and does not add
isolates to a cycle. -/
noncomputable def liftLocal (H : G.Subgraph) (D : Finset H.coe.Subgraph) :
    Finset G.Subgraph := D.image Subgraph.coeSubgraph

open scoped Classical in
omit [Fintype V] in
@[simp] theorem liftLocal_card (H : G.Subgraph) (D : Finset H.coe.Subgraph) :
    (liftLocal H D).card = D.card :=
  Finset.card_image_of_injective _ (Subgraph.coeSubgraph_injective H)

open scoped Classical in
theorem liftLocal_good (H : G.Subgraph) (D : Finset H.coe.Subgraph)
    (hgood : ∀ K ∈ D, Good K.coe) :
    ∀ K ∈ liftLocal H D, Good K.coe := by
  intro K hK
  obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hK
  exact good_map (⟨H.hom, Subgraph.hom_injective⟩ : H.coe.Copy G) (hgood L hL)

open scoped Classical in
omit [Fintype V] in
theorem liftLocal_pairwise (H : G.Subgraph) (D : Finset H.coe.Subgraph)
    (hD : IsDecomposition H.coe D) :
    Set.PairwiseDisjoint (liftLocal H D : Set G.Subgraph) Subgraph.edgeSet := by
  intro K hK L hL hne
  obtain ⟨K', hK', rfl⟩ := Finset.mem_image.mp hK
  obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hL
  change Disjoint (K'.map H.hom).edgeSet (L'.map H.hom).edgeSet
  rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
  exact Set.disjoint_image_of_injective (Sym2.map.injective Subgraph.hom_injective)
    (hD.1 hK' hL' (fun heq => hne (congrArg Subgraph.coeSubgraph heq)))

open scoped Classical in
/-- Exact physical-edge coverage for a local decomposition, including the
empty-support and zero-edge cases. -/
theorem liftLocal_footprint (H : G.Subgraph) (D : Finset H.coe.Subgraph)
    (hD : IsDecomposition H.coe D) : footprint (liftLocal H D) = edges H := by
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨K, hK, heK⟩ := (mem_footprint _ _).mp he
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hK
    apply (mem_edges H e).mpr
    exact Subgraph.edgeSet_mono (Subgraph.coeSubgraph_le L) heK
  · intro e he
    have he' : e ∈ Sym2.map (fun v : H.verts => (v : V)) '' H.coe.edgeSet := by
      rw [H.image_coe_edgeSet_coe]
      exact (mem_edges H e).mp he
    obtain ⟨a, ha, rfl⟩ := he'
    rw [← hD.2] at ha
    obtain ⟨K, hK, haK⟩ := Set.mem_iUnion₂.mp ha
    refine (mem_footprint _ _).mpr ⟨Subgraph.coeSubgraph K,
      Finset.mem_image.mpr ⟨K, hK, rfl⟩, ?_⟩
    change Sym2.map H.hom a ∈ (K.map H.hom).edgeSet
    rw [Subgraph.edgeSet_map]
    exact Set.mem_image_of_mem _ haK

open scoped Classical in
/-- Refine every member of an exact coarse decomposition on its own vertex
subtype.  Supports may overlap; no ambient-order cost is introduced here. -/
theorem refine_isDecomposition (D : Finset G.Subgraph)
    (R : (H : G.Subgraph) → Finset H.coe.Subgraph)
    (hD : IsDecomposition G D)
    (hR : ∀ H ∈ D, IsDecomposition H.coe (R H)) :
    IsDecomposition G (D.biUnion (fun H => liftLocal H (R H))) := by
  apply isDecomposition_biUnion
  · exact fun H hH => liftLocal_pairwise H (R H) (hR H hH)
  · intro H hH K hK hne
    change Disjoint (footprint (liftLocal H (R H))) (footprint (liftLocal K (R K)))
    rw [liftLocal_footprint H (R H) (hR H hH), liftLocal_footprint K (R K) (hR K hK)]
    exact (pairwise_edges_iff D).mp hD.1 hH hK hne
  · calc
      D.biUnion (fun H => footprint (liftLocal H (R H))) = D.biUnion edges := by
        apply Finset.biUnion_congr rfl
        exact fun H hH => liftLocal_footprint H (R H) (hR H hH)
      _ = G.edgeFinset := (isDecomposition_iff D).mp hD |>.2

open scoped Classical in
/-- Local cycle/edge validity is preserved throughout indexed refinement. -/
theorem refine_good (D : Finset G.Subgraph)
    (R : (H : G.Subgraph) → Finset H.coe.Subgraph)
    (hgood : ∀ H ∈ D, ∀ K ∈ R H, Good K.coe) :
    ∀ K ∈ D.biUnion (fun H => liftLocal H (R H)), Good K.coe := by
  intro K hK
  obtain ⟨H, hH, hKH⟩ := Finset.mem_biUnion.mp hK
  exact liftLocal_good H (R H) (hgood H hH) K hKH

open scoped Classical in
/-- Exact cardinality after local-support refinement.  This explicitly rules
out accidental Finset identifications using a genuine edge of every piece. -/
theorem refine_card (D : Finset G.Subgraph)
    (R : (H : G.Subgraph) → Finset H.coe.Subgraph)
    (hD : IsDecomposition G D)
    (hR : ∀ H ∈ D, IsDecomposition H.coe (R H))
    (hgood : ∀ H ∈ D, ∀ K ∈ R H, Good K.coe) :
    (D.biUnion (fun H => liftLocal H (R H))).card = ∑ H ∈ D, (R H).card := by
  rw [biUnion_card_eq_of_good]
  · simp only [liftLocal_card]
  · intro H hH K hK hne
    change Disjoint (footprint (liftLocal H (R H))) (footprint (liftLocal K (R K)))
    rw [liftLocal_footprint H (R H) (hR H hH), liftLocal_footprint K (R K) (hR K hK)]
    exact (pairwise_edges_iff D).mp hD.1 hH hK hne
  · exact fun H hH => liftLocal_good H (R H) (hgood H hH)


/- ## One final residual cleanup -/

open scoped Classical in
omit [Fintype V] in
@[simp] theorem edgeSet_map_ofLE {R : SimpleGraph V} (hR : R ≤ G) (H : R.Subgraph) :
    (H.map (Hom.ofLE hR)).edgeSet = H.edgeSet := by
  rw [Subgraph.edgeSet_map]
  simp

open scoped Classical in
omit [Fintype V] in
theorem map_ofLE_injective {R : SimpleGraph V} (hR : R ≤ G) :
    Function.Injective (Subgraph.map (Hom.ofLE hR)) := by
  intro H K hHK
  ext u v
  · have h : u ∈ (H.map (Hom.ofLE hR)).verts ↔ u ∈ (K.map (Hom.ofLE hR)).verts := by
      rw [hHK]
    simpa using h
  · have h : (H.map (Hom.ofLE hR)).Adj u v ↔ (K.map (Hom.ofLE hR)).Adj u v := by
      rw [hHK]
    simpa [Subgraph.map_adj, Relation.Map] using h

open scoped Classical in
/-- Promote only the final residual family, using the native graph inclusion. -/
noncomputable def liftResidual {R : SimpleGraph V} (hR : R ≤ G) (D : Finset R.Subgraph) :
    Finset G.Subgraph := D.image (Subgraph.map (Hom.ofLE hR))

open scoped Classical in
omit [Fintype V] in
@[simp] theorem liftResidual_card {R : SimpleGraph V} (hR : R ≤ G) (D : Finset R.Subgraph) :
    (liftResidual hR D).card = D.card :=
  Finset.card_image_of_injective _ (map_ofLE_injective hR)

open scoped Classical in
theorem liftResidual_good {R : SimpleGraph V} (hR : R ≤ G) (D : Finset R.Subgraph)
    (hgood : ∀ H ∈ D, Good H.coe) :
    ∀ H ∈ liftResidual hR D, Good H.coe := by
  intro H hH
  obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hH
  exact good_map (Copy.ofLE R G hR) (hgood K hK)

open scoped Classical in
omit [Fintype V] in
theorem liftResidual_pairwise {R : SimpleGraph V} (hR : R ≤ G) (D : Finset R.Subgraph)
    (hD : IsDecomposition R D) :
    Set.PairwiseDisjoint (liftResidual hR D : Set G.Subgraph) Subgraph.edgeSet := by
  intro H hH K hK hne
  obtain ⟨H', hH', rfl⟩ := Finset.mem_image.mp hH
  obtain ⟨K', hK', rfl⟩ := Finset.mem_image.mp hK
  change Disjoint (H'.map (Hom.ofLE hR)).edgeSet (K'.map (Hom.ofLE hR)).edgeSet
  rw [edgeSet_map_ofLE, edgeSet_map_ofLE]
  exact hD.1 hH' hK' (fun heq => hne (congrArg (Subgraph.map (Hom.ofLE hR)) heq))

open scoped Classical in
@[simp] theorem liftResidual_footprint {R : SimpleGraph V} (hR : R ≤ G)
    (D : Finset R.Subgraph) (hD : IsDecomposition R D) :
    footprint (liftResidual hR D) = R.edgeFinset := by
  apply Finset.coe_injective
  rw [coe_footprint, coe_edgeFinset, ← hD.2]
  ext e
  simp only [Set.mem_iUnion, liftResidual, Finset.mem_image]
  constructor
  · rintro ⟨H, ⟨K, hK, rfl⟩, he⟩
    exact ⟨K, hK, by simpa only [edgeSet_map_ofLE] using he⟩
  · rintro ⟨K, hK, he⟩
    exact ⟨K.map (Hom.ofLE hR), ⟨K, hK, rfl⟩, by simpa only [edgeSet_map_ofLE] using he⟩

open scoped Classical in
theorem disjoint_members_of_footprints {D E : Finset G.Subgraph}
    (hDE : Disjoint (footprint D) (footprint E))
    {H K : G.Subgraph} (hH : H ∈ D) (hK : K ∈ E) : Disjoint H.edgeSet K.edgeSet := by
  have hd := hDE.mono (edges_subset_footprint hH) (edges_subset_footprint hK)
  simpa only [coe_edges] using Finset.disjoint_coe.mpr hd

open scoped Classical in
theorem pairwise_union (D E : Finset G.Subgraph)
    (hD : Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet)
    (hE : Set.PairwiseDisjoint (E : Set G.Subgraph) Subgraph.edgeSet)
    (hDE : Disjoint (footprint D) (footprint E)) :
    Set.PairwiseDisjoint ((D ∪ E : Finset G.Subgraph) : Set G.Subgraph) Subgraph.edgeSet := by
  intro H hH K hK hne
  rcases Finset.mem_union.mp hH with hH | hH <;>
    rcases Finset.mem_union.mp hK with hK | hK
  · exact hD hH hK hne
  · exact disjoint_members_of_footprints hDE hH hK
  · exact disjoint_members_of_footprints hDE.symm hH hK
  · exact hE hH hK hne

open scoped Classical in
theorem disjoint_families_of_footprints {D E : Finset G.Subgraph}
    (hDE : Disjoint (footprint D) (footprint E))
    (hgood : ∀ H ∈ D, Good H.coe) : Disjoint D E := by
  apply Finset.disjoint_left.mpr
  intro H hHD hHE
  obtain ⟨e, he⟩ := edges_nonempty_of_good (hgood H hHD)
  exact Finset.disjoint_left.mp hDE
    (edges_subset_footprint hHD he) (edges_subset_footprint hHE he)

open scoped Classical in
/-- The actual final output family: all previously emitted pieces and exactly
one residual cleanup, promoted to the original ambient graph. -/
noncomputable def finish (I : Finset ι) (D : ι → Finset G.Subgraph)
    {R : SimpleGraph V} (hR : R ≤ G) (DR : Finset R.Subgraph) : Finset G.Subgraph :=
  I.biUnion D ∪ liftResidual hR DR

open scoped Classical in
theorem finish_good (I : Finset ι) (D : ι → Finset G.Subgraph)
    {R : SimpleGraph V} (hR : R ≤ G) (DR : Finset R.Subgraph)
    (hgood : ∀ i ∈ I, ∀ H ∈ D i, Good H.coe)
    (hRgood : ∀ H ∈ DR, Good H.coe) :
    ∀ H ∈ finish I D hR DR, Good H.coe := by
  intro H hH
  rcases Finset.mem_union.mp hH with hH | hH
  · obtain ⟨i, hi, hHi⟩ := Finset.mem_biUnion.mp hH
    exact hgood i hi H hHi
  · exact liftResidual_good hR DR hRgood H hH

open scoped Classical in
/-- Final exact decomposition theorem.  Every hypothesis is a finite physical
edge-ledger condition, plus the explicitly supplied final cleanup. -/
theorem finish_isDecomposition (I : Finset ι) (D : ι → Finset G.Subgraph)
    {R : SimpleGraph V} (hR : R ≤ G) (DR : Finset R.Subgraph)
    (hlocal : ∀ i ∈ I, Set.PairwiseDisjoint (D i : Set G.Subgraph) Subgraph.edgeSet)
    (hcross : Set.PairwiseDisjoint (I : Set ι) (fun i => footprint (D i)))
    (hres : ∀ i ∈ I, Disjoint (footprint (D i)) R.edgeFinset)
    (hcover : I.biUnion (fun i => footprint (D i)) ∪ R.edgeFinset = G.edgeFinset)
    (hDR : IsDecomposition R DR) : IsDecomposition G (finish I D hR DR) := by
  apply (isDecomposition_iff _).mpr
  constructor
  · apply pairwise_union
    · exact pairwise_biUnion I D hlocal hcross
    · exact liftResidual_pairwise hR DR hDR
    · rw [footprint_biUnion, liftResidual_footprint hR DR hDR]
      exact (Finset.disjoint_biUnion_left _ _ _).mpr hres
  · simpa only [finish, footprint_union, footprint_biUnion,
      liftResidual_footprint hR DR hDR] using hcover

open scoped Classical in
omit [Fintype V] in
/-- No edge nonemptiness or decomposition assumptions are needed for the upper
bound; Finset identification can only decrease the number of pieces. -/
theorem finish_card_le (I : Finset ι) (D : ι → Finset G.Subgraph)
    {R : SimpleGraph V} (hR : R ≤ G) (DR : Finset R.Subgraph) :
    (finish I D hR DR).card ≤ (∑ i ∈ I, (D i).card) + DR.card := by
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (biUnion_card_le I D) (liftResidual_card hR DR).le)

open scoped Classical in
/-- With genuine old pieces, the final count is exactly the sum of all local
counts and the residual count, not just bounded by it. -/
theorem finish_card_eq (I : Finset ι) (D : ι → Finset G.Subgraph)
    {R : SimpleGraph V} (hR : R ≤ G) (DR : Finset R.Subgraph)
    (hcross : Set.PairwiseDisjoint (I : Set ι) (fun i => footprint (D i)))
    (hres : ∀ i ∈ I, Disjoint (footprint (D i)) R.edgeFinset)
    (hgood : ∀ i ∈ I, ∀ H ∈ D i, Good H.coe)
    (hDR : IsDecomposition R DR) :
    (finish I D hR DR).card = (∑ i ∈ I, (D i).card) + DR.card := by
  have hd : Disjoint (I.biUnion D) (liftResidual hR DR) := by
    apply disjoint_families_of_footprints
    · rw [footprint_biUnion, liftResidual_footprint hR DR hDR]
      exact (Finset.disjoint_biUnion_left _ _ _).mpr hres
    · intro H hH
      obtain ⟨i, hi, hHi⟩ := Finset.mem_biUnion.mp hH
      exact hgood i hi H hHi
  rw [finish, Finset.card_union_of_disjoint hd, biUnion_card_eq_of_good I D hcross hgood,
    liftResidual_card]

open scoped Classical in
/-- Independent exact conservation of original edges, useful for checking a
ledger before any residual decomposition is applied. -/
theorem edge_count_conservation (I : Finset ι) (D : ι → Finset G.Subgraph)
    (R : SimpleGraph V)
    (hlocal : ∀ i ∈ I, Set.PairwiseDisjoint (D i : Set G.Subgraph) Subgraph.edgeSet)
    (hcross : Set.PairwiseDisjoint (I : Set ι) (fun i => footprint (D i)))
    (hres : ∀ i ∈ I, Disjoint (footprint (D i)) R.edgeFinset)
    (hcover : I.biUnion (fun i => footprint (D i)) ∪ R.edgeFinset = G.edgeFinset) :
    (∑ i ∈ I, ∑ H ∈ D i, H.coe.edgeFinset.card) + R.edgeFinset.card = G.edgeFinset.card := by
  calc
    _ = (I.biUnion (fun i => footprint (D i))).card + R.edgeFinset.card := by
      rw [Finset.card_biUnion hcross]
      congr 1
      exact Finset.sum_congr rfl (fun i hi => (footprint_card (D i) (hlocal i hi)).symm)
    _ = (I.biUnion (fun i => footprint (D i)) ∪ R.edgeFinset).card :=
      (Finset.card_union_of_disjoint ((Finset.disjoint_biUnion_left _ _ _).mpr hres)).symm
    _ = G.edgeFinset.card := congrArg Finset.card hcover

open scoped Classical in
/-- Integration endpoint with real-valued budgets.  This applies the residual
cleanup exactly once and returns the native final graph decomposition. -/
theorem exists_finish_bound (I : Finset ι) (D : ι → Finset G.Subgraph)
    {R : SimpleGraph V} (hR : R ≤ G) (cost : ι → ℝ) (b : ℝ)
    (hlocal : ∀ i ∈ I, Set.PairwiseDisjoint (D i : Set G.Subgraph) Subgraph.edgeSet)
    (hcross : Set.PairwiseDisjoint (I : Set ι) (fun i => footprint (D i)))
    (hres : ∀ i ∈ I, Disjoint (footprint (D i)) R.edgeFinset)
    (hcover : I.biUnion (fun i => footprint (D i)) ∪ R.edgeFinset = G.edgeFinset)
    (hgood : ∀ i ∈ I, ∀ H ∈ D i, Good H.coe)
    (hcost : ∀ i ∈ I, ((D i).card : ℝ) ≤ cost i)
    (hcleanup : ∃ DR : Finset R.Subgraph, (∀ H ∈ DR, Good H.coe) ∧
      IsDecomposition R DR ∧ (DR.card : ℝ) ≤ b) :
    ∃ F : Finset G.Subgraph, (∀ H ∈ F, Good H.coe) ∧ IsDecomposition G F ∧
      (F.card : ℝ) ≤ (∑ i ∈ I, cost i) + b := by
  obtain ⟨DR, hRgood, hDR, hDRcost⟩ := hcleanup
  refine ⟨finish I D hR DR, finish_good I D hR DR hgood hRgood,
    finish_isDecomposition I D hR DR hlocal hcross hres hcover hDR, ?_⟩
  calc
    ((finish I D hR DR).card : ℝ) ≤ (∑ i ∈ I, ((D i).card : ℝ)) + (DR.card : ℝ) := by
      exact_mod_cast finish_card_le I D hR DR
    _ ≤ (∑ i ∈ I, cost i) + b := add_le_add (Finset.sum_le_sum hcost) hDRcost


end GlobalDecomposition26

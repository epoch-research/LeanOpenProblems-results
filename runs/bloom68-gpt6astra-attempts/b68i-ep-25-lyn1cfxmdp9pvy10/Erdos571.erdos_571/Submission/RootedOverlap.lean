import Submission.RootedGraph

/-!
# Balanced overlap counting for rooted copies

An indexed finite family of injective vertex maps of a balanced rooted graph,
all agreeing on the roots, satisfies `b * #nonroots ≤ a * #edges`, where
`a = Fintype.card U` and `b = F.edgeCount`. The unions count distinct vertices
and unordered edges, while the upper bound `#edges ≤ #indices * b` counts
indices. In particular, repeated copies and the empty family are allowed.

There is no host graph, finiteness assumption on the host vertex type, or
bipartition assumption. The common root map need not be given as an embedding:
its injectivity follows from any one of the copies. All counts are natural
numbers, so no positivity assumptions or division are needed.

The main results are `Balanced.overlap_bounds` (arbitrary index finsets) and
`Balanced.overlap_bounds_fin` (`s` indexed copies). The key step is
`incidentEdges_new_subset`: every edge incident to a newly introduced nonroot
is a new edge. Root agreement and injectivity exclude a collision of such a
vertex with any root in an earlier copy.

The final sections supply bijections for image vertices and edges, disjointness
of roots and nonroots, and `vertexUnion_coordinateValues_card_le`. The latter
bounds the number of scalar generators by `d * (r + u)` for a host with `d`
coordinates per vertex, without assuming scalar coordinate values are distinct.
-/

namespace Erdos571Proof
namespace RootedGraph

variable {R U V ι : Type*}

/-- Agreement with one injective copy forces the common root map to be injective. -/
theorem sharedRoots_injective (g : R ⊕ U ↪ V) (w : R → V)
    (hw : ∀ r, g (Sum.inl r) = w r) : Function.Injective w := by
  intro r s h
  exact Sum.inl.inj (g.injective ((hw r).trans (h.trans (hw s).symm)))

/-- A nonroot in a copy cannot coincide with any of its prescribed roots. -/
theorem nonroot_ne_root (g : R ⊕ U ↪ V) (w : R → V)
    (hw : ∀ r, g (Sum.inl r) = w r) (u : U) (r : R) :
    g (Sum.inr u) ≠ w r := by
  intro h
  have h' := g.injective (h.trans (hw r).symm)
  cases h'

/-- For a nonempty family, injectivity of the common root map is automatic. -/
theorem sharedRoots_injective_of_nonempty (I : Finset ι) (f : ι → R ⊕ U ↪ V)
    (w : R → V) (hw : ∀ i ∈ I, ∀ r, f i (Sum.inl r) = w r) (hI : I.Nonempty) :
    Function.Injective w := by
  obtain ⟨i, hi⟩ := hI
  exact sharedRoots_injective (f i) w (hw i hi)

section Nonroots

variable [Fintype U]

open Classical in
/-- The nonroot vertices of one injective copy. -/
noncomputable def nonrootImage (g : R ⊕ U ↪ V) : Finset V :=
  Finset.univ.image (fun u => g (Sum.inr u))

@[simp]
theorem mem_nonrootImage (g : R ⊕ U ↪ V) (v : V) :
    v ∈ nonrootImage g ↔ ∃ u, g (Sum.inr u) = v := by
  classical
  simp [nonrootImage]

@[simp]
theorem card_nonrootImage (g : R ⊕ U ↪ V) :
    (nonrootImage g).card = Fintype.card U := by
  classical
  rw [nonrootImage, Finset.card_image_of_injective]
  · exact Finset.card_univ
  · exact g.injective.comp Sum.inr_injective

open Classical in
/-- The distinct nonroot vertices in an indexed finite family of copies. -/
noncomputable def nonrootUnion (I : Finset ι) (f : ι → R ⊕ U ↪ V) : Finset V :=
  I.biUnion (fun i => nonrootImage (f i))

@[simp]
theorem mem_nonrootUnion (I : Finset ι) (f : ι → R ⊕ U ↪ V) (v : V) :
    v ∈ nonrootUnion I f ↔ ∃ i ∈ I, ∃ u, f i (Sum.inr u) = v := by
  classical
  simp [nonrootUnion]

@[simp]
theorem nonrootUnion_empty (f : ι → R ⊕ U ↪ V) : nonrootUnion ∅ f = ∅ := by
  classical
  simp [nonrootUnion]

open Classical in
@[simp]
theorem nonrootUnion_insert (I : Finset ι) (f : ι → R ⊕ U ↪ V) (i : ι) :
    nonrootUnion (insert i I) f = nonrootImage (f i) ∪ nonrootUnion I f := by
  simp [nonrootUnion]

/-- No nonroot of any copy is a shared root. -/
theorem root_not_mem_nonrootUnion (I : Finset ι) (f : ι → R ⊕ U ↪ V)
    (w : R → V) (hw : ∀ i ∈ I, ∀ r, f i (Sum.inl r) = w r) (r : R) :
    w r ∉ nonrootUnion I f := by
  intro h
  obtain ⟨i, hi, u, hu⟩ := (mem_nonrootUnion I f (w r)).mp h
  exact nonroot_ne_root (f i) w (hw i hi) u r hu

/-- Set-valued root disjointness does not require `R` to be finite. -/
theorem roots_disjoint_nonrootUnion (I : Finset ι) (f : ι → R ⊕ U ↪ V)
    (w : R → V) (hw : ∀ i ∈ I, ∀ r, f i (Sum.inl r) = w r) :
    Disjoint (Set.range w) (nonrootUnion I f : Set V) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨r, rfl⟩ hv
  exact root_not_mem_nonrootUnion I f w hw r hv

/-- A family of `#I` copies uses at most `#I * #U` nonroot vertices. -/
theorem nonrootUnion_card_le (I : Finset ι) (f : ι → R ⊕ U ↪ V) :
    (nonrootUnion I f).card ≤ I.card * Fintype.card U := by
  classical
  exact Finset.card_biUnion_le_card_mul I _ _ (fun i _ => (card_nonrootImage (f i)).le)

open Classical in
/-- Nonroots of the next copy whose images are absent from the old nonroot set. -/
noncomputable def newNonroots (g : R ⊕ U ↪ V) (A : Finset V) : Finset U :=
  Finset.univ.filter (fun u => g (Sum.inr u) ∉ A)

@[simp]
theorem mem_newNonroots (g : R ⊕ U ↪ V) (A : Finset V) (u : U) :
    u ∈ newNonroots g A ↔ g (Sum.inr u) ∉ A := by
  classical
  simp [newNonroots]

open Classical in
/-- Injective images identify the newly introduced nonroots with the set difference. -/
theorem image_newNonroots (g : R ⊕ U ↪ V) (A : Finset V) :
    (newNonroots g A).image (fun u => g (Sum.inr u)) = nonrootImage g \ A := by
  ext v
  simp only [Finset.mem_image, mem_newNonroots, Finset.mem_sdiff, mem_nonrootImage]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, rfl⟩, hu⟩
  · rintro ⟨⟨u, rfl⟩, hu⟩
    exact ⟨u, hu, rfl⟩

open Classical in
/-- New nonroots are counted without multiplicity. -/
theorem card_newNonroots (g : R ⊕ U ↪ V) (A : Finset V) :
    (newNonroots g A).card = (nonrootImage g \ A).card := by
  rw [← image_newNonroots]
  symm
  exact Finset.card_image_of_injective _ (fun u v h => Sum.inr.inj (g.injective h))

open Classical in
/-- The exact increment in the number of distinct nonroot vertices. -/
theorem card_newNonroots_add (g : R ⊕ U ↪ V) (A : Finset V) :
    (newNonroots g A).card + A.card = (nonrootImage g ∪ A).card := by
  rw [card_newNonroots]
  exact Finset.card_sdiff_add_card _ _

/-- The nonroot image of an injective copy is in bijection with the base nonroots. -/
noncomputable def nonrootImageEquiv (g : R ⊕ U ↪ V) : U ≃ nonrootImage g :=
  Equiv.ofBijective
    (fun u => ⟨g (Sum.inr u), (mem_nonrootImage g _).mpr ⟨u, rfl⟩⟩)
    ⟨fun _ _ h => Sum.inr.inj (g.injective (congrArg Subtype.val h)), by
      rintro ⟨v, hv⟩
      obtain ⟨u, hu⟩ := (mem_nonrootImage g v).mp hv
      exact ⟨u, Subtype.ext hu⟩⟩

@[simp]
theorem nonrootImageEquiv_val (g : R ⊕ U ↪ V) (u : U) :
    (nonrootImageEquiv g u).val = g (Sum.inr u) := rfl

open Classical in
/-- The new nonroot labels correspond bijectively to the new host vertices. -/
noncomputable def newNonrootsEquiv (g : R ⊕ U ↪ V) (A : Finset V) :
    newNonroots g A ≃ (nonrootImage g \ A : Finset V) :=
  Equiv.ofBijective
    (fun u => ⟨g (Sum.inr u.val), Finset.mem_sdiff.mpr
      ⟨(mem_nonrootImage g _).mpr ⟨u.val, rfl⟩, (mem_newNonroots g A u.val).mp u.property⟩⟩)
    ⟨fun _ _ h => Subtype.ext (Sum.inr.inj (g.injective (congrArg Subtype.val h))), by
      rintro ⟨v, hv⟩
      obtain ⟨hv, hnot⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨u, rfl⟩ := (mem_nonrootImage g v).mp hv
      exact ⟨⟨u, (mem_newNonroots g A u).mpr hnot⟩, rfl⟩⟩

@[simp]
theorem newNonrootsEquiv_val (g : R ⊕ U ↪ V) (A : Finset V) (u : newNonroots g A) :
    (newNonrootsEquiv g A u).val = g (Sum.inr u.val) := rfl

end Nonroots

section Edges

variable [Fintype R] [Fintype U] (F : RootedGraph R U)

open Classical in
/-- The unordered edge image of one copy. No host adjacency is needed. -/
noncomputable def edgeImage (g : R ⊕ U ↪ V) : Finset (Sym2 V) :=
  F.graph.edgeFinset.image (Sym2.map g)

@[simp]
theorem mem_edgeImage (g : R ⊕ U ↪ V) (e : Sym2 V) :
    e ∈ F.edgeImage g ↔ ∃ e₀ ∈ F.graph.edgeSet, Sym2.map g e₀ = e := by
  classical
  simp [edgeImage]

/-- Mapping both endpoints by an injection does not identify distinct edges. -/
@[simp]
theorem card_edgeImage (g : R ⊕ U ↪ V) : (F.edgeImage g).card = F.edgeCount := by
  classical
  rw [edgeImage, Finset.card_image_of_injective _ (Sym2.map.injective g.injective),
    F.edgeCount_eq_card_edgeFinset]

/-- Each base edge corresponds to exactly one edge in the image of a copy. -/
noncomputable def edgeImageEquiv (g : R ⊕ U ↪ V) : F.graph.edgeSet ≃ F.edgeImage g :=
  Equiv.ofBijective
    (fun e => ⟨Sym2.map g e.val, (F.mem_edgeImage g _).mpr ⟨e.val, e.property, rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (Sym2.map.injective g.injective (congrArg Subtype.val h)), by
      rintro ⟨e, he⟩
      obtain ⟨e₀, he₀, h⟩ := (F.mem_edgeImage g e).mp he
      exact ⟨⟨e₀, he₀⟩, Subtype.ext h⟩⟩

@[simp]
theorem edgeImageEquiv_val (g : R ⊕ U ↪ V) (e : F.graph.edgeSet) :
    (F.edgeImageEquiv g e).val = Sym2.map g e.val := rfl

open Classical in
/-- The distinct unordered edges in an indexed finite family of copies. -/
noncomputable def edgeUnion (I : Finset ι) (f : ι → R ⊕ U ↪ V) : Finset (Sym2 V) :=
  I.biUnion (fun i => F.edgeImage (f i))

@[simp]
theorem mem_edgeUnion (I : Finset ι) (f : ι → R ⊕ U ↪ V) (e : Sym2 V) :
    e ∈ F.edgeUnion I f ↔ ∃ i ∈ I, ∃ e₀ ∈ F.graph.edgeSet, Sym2.map (f i) e₀ = e := by
  classical
  simp [edgeUnion]

@[simp]
theorem edgeUnion_empty (f : ι → R ⊕ U ↪ V) : F.edgeUnion ∅ f = ∅ := by
  classical
  simp [edgeUnion]

open Classical in
@[simp]
theorem edgeUnion_insert (I : Finset ι) (f : ι → R ⊕ U ↪ V) (i : ι) :
    F.edgeUnion (insert i I) f = F.edgeImage (f i) ∪ F.edgeUnion I f := by
  simp [edgeUnion]

/-- The edge union has at most one base edge count per index, even with repetitions. -/
theorem edgeUnion_card_le (I : Finset ι) (f : ι → R ⊕ U ↪ V) :
    (F.edgeUnion I f).card ≤ I.card * F.edgeCount := by
  classical
  exact Finset.card_biUnion_le_card_mul I _ _ (fun i _ => (F.card_edgeImage (f i)).le)

/-- Every endpoint in the edge union is either a shared root or an old nonroot. -/
theorem edgeUnion_endpoint (I : Finset ι) (f : ι → R ⊕ U ↪ V) (w : R → V)
    (hw : ∀ i ∈ I, ∀ r, f i (Sum.inl r) = w r)
    {e : Sym2 V} (he : e ∈ F.edgeUnion I f) {v : V} (hv : v ∈ e) :
    (∃ r, w r = v) ∨ v ∈ nonrootUnion I f := by
  obtain ⟨i, hi, e₀, _, rfl⟩ := (F.mem_edgeUnion I f e).mp he
  obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hv
  cases x with
  | inl r => exact Or.inl ⟨r, (hw i hi r).symm.trans hx⟩
  | inr u => exact Or.inr ((mem_nonrootUnion I f v).mpr ⟨i, hi, u, hx⟩)

open Classical in
/-- All edges incident to a new nonroot are new edges. In particular a new nonroot
cannot be a root of an earlier copy, because the root maps agree. -/
theorem incidentEdges_new_subset (I : Finset ι) (f : ι → R ⊕ U ↪ V) (w : R → V)
    (hw : ∀ i ∈ I, ∀ r, f i (Sum.inl r) = w r)
    (g : R ⊕ U ↪ V) (hg : ∀ r, g (Sum.inl r) = w r) :
    (F.incidentEdges (newNonroots g (nonrootUnion I f))).image (Sym2.map g) ⊆
      F.edgeImage g \ F.edgeUnion I f := by
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hedge, u, hu, hue⟩ := (F.mem_incidentEdges _ _).mp he₀
  refine Finset.mem_sdiff.mpr ⟨(F.mem_edgeImage _ _).mpr ⟨e₀, hedge, rfl⟩, ?_⟩
  intro hold
  have hv : g (Sum.inr u) ∈ Sym2.map g e₀ := Sym2.mem_map.mpr ⟨Sum.inr u, hue, rfl⟩
  rcases F.edgeUnion_endpoint I f w hw hold hv with ⟨r, hr⟩ | hA
  · exact nonroot_ne_root g w hg u r hr.symm
  · exact (mem_newNonroots g (nonrootUnion I f) u).mp hu hA

open Classical in
/-- The distinct new edges dominate the incident-edge count of the new nonroots. -/
theorem incidentCount_new_le (I : Finset ι) (f : ι → R ⊕ U ↪ V) (w : R → V)
    (hw : ∀ i ∈ I, ∀ r, f i (Sum.inl r) = w r)
    (g : R ⊕ U ↪ V) (hg : ∀ r, g (Sum.inl r) = w r) :
    F.incidentCount (newNonroots g (nonrootUnion I f)) ≤
      (F.edgeImage g \ F.edgeUnion I f).card := by
  calc
    F.incidentCount (newNonroots g (nonrootUnion I f)) =
        ((F.incidentEdges (newNonroots g (nonrootUnion I f))).image (Sym2.map g)).card := by
      rw [Finset.card_image_of_injective _ (Sym2.map.injective g.injective)]
      rfl
    _ ≤ _ := Finset.card_le_card (F.incidentEdges_new_subset I f w hw g hg)

end Edges

section Balanced

variable [Fintype R] [Fintype U] {F : RootedGraph R U}

open Classical in
/-- The incremental balanced-overlap inequality for adjoining one more copy. -/
theorem Balanced.new_edges_bound (hF : F.Balanced)
    (I : Finset ι) (f : ι → R ⊕ U ↪ V) (w : R → V)
    (hw : ∀ i ∈ I, ∀ r, f i (Sum.inl r) = w r)
    (g : R ⊕ U ↪ V) (hg : ∀ r, g (Sum.inl r) = w r) :
    F.edgeCount * (newNonroots g (nonrootUnion I f)).card ≤
      Fintype.card U * (F.edgeImage g \ F.edgeUnion I f).card :=
  (hF _).trans (Nat.mul_le_mul_left _ (F.incidentCount_new_le I f w hw g hg))

/-- Balanced overlap counting for an arbitrary finite indexed family. The host may
be infinite and different indices may specify the same embedding. -/
theorem Balanced.overlap_bound (hF : F.Balanced)
    (I : Finset ι) (f : ι → R ⊕ U ↪ V) (w : R → V)
    (hw : ∀ i ∈ I, ∀ r, f i (Sum.inl r) = w r) :
    F.edgeCount * (nonrootUnion I f).card ≤ Fintype.card U * (F.edgeUnion I f).card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hwI : ∀ j ∈ I, ∀ r, f j (Sum.inl r) = w r :=
      fun j hj => hw j (Finset.mem_insert_of_mem hj)
    have hwi : ∀ r, f i (Sum.inl r) = w r := hw i (Finset.mem_insert_self i I)
    have hnew := hF.new_edges_bound I f w hwI (f i) hwi
    have hA := card_newNonroots_add (f i) (nonrootUnion I f)
    have hE := Finset.card_sdiff_add_card (F.edgeImage (f i)) (F.edgeUnion I f)
    rw [nonrootUnion_insert, edgeUnion_insert, ← hA, ← hE, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add hnew (ih hwI)

/-- Both overlap bounds, with the edge upper bound counting indices rather than
requiring copies to be distinct. -/
theorem Balanced.overlap_bounds (hF : F.Balanced)
    (I : Finset ι) (f : ι → R ⊕ U ↪ V) (w : R → V)
    (hw : ∀ i ∈ I, ∀ r, f i (Sum.inl r) = w r) :
    F.edgeCount * (nonrootUnion I f).card ≤ Fintype.card U * (F.edgeUnion I f).card ∧
      (F.edgeUnion I f).card ≤ I.card * F.edgeCount :=
  ⟨hF.overlap_bound I f w hw, F.edgeUnion_card_le I f⟩

/-- The `s`-indexed form used in the algebraic overlap argument. This also holds
for `s = 0`, and does not assume positive density or any distinctness of copies. -/
theorem Balanced.overlap_bounds_fin (hF : F.Balanced) {s : ℕ}
    (f : Fin s → R ⊕ U ↪ V) (w : R → V)
    (hw : ∀ i r, f i (Sum.inl r) = w r) :
    F.edgeCount * (nonrootUnion Finset.univ f).card ≤
        Fintype.card U * (F.edgeUnion Finset.univ f).card ∧
      (F.edgeUnion Finset.univ f).card ≤ s * F.edgeCount := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    hF.overlap_bounds Finset.univ f w (fun i _ => hw i)

end Balanced

section Vertices

variable [Fintype R] [Fintype U]

open Classical in
/-- The prescribed roots, including when the family of copies is empty. -/
noncomputable def rootImage (w : R → V) : Finset V := Finset.univ.image w

@[simp]
theorem mem_rootImage (w : R → V) (v : V) :
    v ∈ rootImage w ↔ ∃ r, w r = v := by
  classical
  simp [rootImage]

theorem rootImage_card_le (w : R → V) : (rootImage w).card ≤ Fintype.card R := by
  classical
  exact Finset.card_image_le.trans_eq Finset.card_univ

theorem card_rootImage (w : R → V) (hw : Function.Injective w) :
    (rootImage w).card = Fintype.card R := by
  classical
  rw [rootImage, Finset.card_image_of_injective _ hw, Finset.card_univ]

/-- The finite root image is disjoint from every nonroot occurring in the family. -/
theorem rootImage_disjoint_nonrootUnion (I : Finset ι) (f : ι → R ⊕ U ↪ V)
    (w : R → V) (hw : ∀ i ∈ I, ∀ r, f i (Sum.inl r) = w r) :
    Disjoint (rootImage w) (nonrootUnion I f) := by
  apply Finset.disjoint_left.mpr
  intro v hv hA
  obtain ⟨r, rfl⟩ := (mem_rootImage w v).mp hv
  exact root_not_mem_nonrootUnion I f w hw r hA

open Classical in
/-- The distinct nonroots together with the prescribed roots. Roots are included
even for an empty family, as needed for the field generated by all coordinates. -/
noncomputable def vertexUnion (I : Finset ι) (f : ι → R ⊕ U ↪ V) (w : R → V) :
    Finset V := rootImage w ∪ nonrootUnion I f

@[simp]
theorem mem_vertexUnion (I : Finset ι) (f : ι → R ⊕ U ↪ V) (w : R → V) (v : V) :
    v ∈ vertexUnion I f w ↔ (∃ r, w r = v) ∨ v ∈ nonrootUnion I f := by
  classical
  simp only [vertexUnion, Finset.mem_union, mem_rootImage]

/-- This upper bound needs neither root injectivity nor root agreement. -/
theorem vertexUnion_card_le (I : Finset ι) (f : ι → R ⊕ U ↪ V) (w : R → V) :
    (vertexUnion I f w).card ≤ Fintype.card R + (nonrootUnion I f).card := by
  classical
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (rootImage_card_le w) _)

/-- The exact count of vertices, with the roots counted once. Injectivity of `w`
is automatic for a nonempty family by `sharedRoots_injective_of_nonempty`. -/
theorem card_vertexUnion (I : Finset ι) (f : ι → R ⊕ U ↪ V) (w : R → V)
    (hw : ∀ i ∈ I, ∀ r, f i (Sum.inl r) = w r) (hwinj : Function.Injective w) :
    (vertexUnion I f w).card = Fintype.card R + (nonrootUnion I f).card := by
  classical
  rw [vertexUnion, Finset.card_union_of_disjoint (rootImage_disjoint_nonrootUnion I f w hw),
    card_rootImage w hwinj]

/-- Every vertex of every indexed copy lies in the finite vertex union. -/
theorem copy_mem_vertexUnion (I : Finset ι) (f : ι → R ⊕ U ↪ V) (w : R → V)
    (hw : ∀ i ∈ I, ∀ r, f i (Sum.inl r) = w r) {i : ι} (hi : i ∈ I) (x : R ⊕ U) :
    f i x ∈ vertexUnion I f w := by
  apply (mem_vertexUnion I f w _).mpr
  cases x with
  | inl r => exact Or.inl ⟨r, (hw i hi r).symm⟩
  | inr u => exact Or.inr ((mem_nonrootUnion I f _).mpr ⟨i, hi, u, rfl⟩)

/-- Both endpoints of every edge in the union lie in its finite vertex set. -/
theorem edgeUnion_endpoint_mem_vertexUnion (F : RootedGraph R U)
    (I : Finset ι) (f : ι → R ⊕ U ↪ V) (w : R → V)
    (hw : ∀ i ∈ I, ∀ r, f i (Sum.inl r) = w r)
    {e : Sym2 V} (he : e ∈ F.edgeUnion I f) {v : V} (hv : v ∈ e) :
    v ∈ vertexUnion I f w :=
  (mem_vertexUnion I f w v).mpr (F.edgeUnion_endpoint I f w hw he hv)

/-- A bijective labelling of the finite root image. -/
noncomputable def rootImageEquiv (w : R → V) (hw : Function.Injective w) :
    R ≃ rootImage w :=
  Equiv.ofBijective (fun r => ⟨w r, (mem_rootImage w _).mpr ⟨r, rfl⟩⟩)
    ⟨fun _ _ h => hw (congrArg Subtype.val h), by
      rintro ⟨v, hv⟩
      obtain ⟨r, hr⟩ := (mem_rootImage w v).mp hv
      exact ⟨r, Subtype.ext hr⟩⟩

@[simp]
theorem rootImageEquiv_val (w : R → V) (hw : Function.Injective w) (r : R) :
    (rootImageEquiv w hw r).val = w r := rfl

open Classical in
/-- Distinct host vertices are labelled by the roots and the distinct nonroots,
not by all the (possibly repeated) copy labels. -/
noncomputable def vertexUnionEquiv (I : Finset ι) (f : ι → R ⊕ U ↪ V) (w : R → V)
    (hw : ∀ i ∈ I, ∀ r, f i (Sum.inl r) = w r) (hwinj : Function.Injective w) :
    (R ⊕ nonrootUnion I f) ≃ vertexUnion I f w :=
  (Equiv.sumCongr (rootImageEquiv w hwinj) (Equiv.refl _)).trans
    (Equiv.Finset.union _ _ (rootImage_disjoint_nonrootUnion I f w hw))

@[simp]
theorem vertexUnionEquiv_inl_val (I : Finset ι) (f : ι → R ⊕ U ↪ V) (w : R → V)
    (hw : ∀ i ∈ I, ∀ r, f i (Sum.inl r) = w r) (hwinj : Function.Injective w) (r : R) :
    (vertexUnionEquiv I f w hw hwinj (Sum.inl r)).val = w r := rfl

@[simp]
theorem vertexUnionEquiv_inr_val (I : Finset ι) (f : ι → R ⊕ U ↪ V) (w : R → V)
    (hw : ∀ i ∈ I, ∀ r, f i (Sum.inl r) = w r) (hwinj : Function.Injective w)
    (v : nonrootUnion I f) :
    (vertexUnionEquiv I f w hw hwinj (Sum.inr v)).val = v.val := rfl

end Vertices

section Coordinates

variable {κ K : Type*} [Fintype κ]

open Classical in
/-- Scalar coordinate values of a finite vertex set. The codomain can be any type;
no field structure is needed for the generator-count estimate. -/
noncomputable def coordinateValues (A : Finset V) (coord : V → κ → K) : Finset K :=
  (A.product Finset.univ).image (fun p => coord p.1 p.2)

@[simp]
theorem mem_coordinateValues (A : Finset V) (coord : V → κ → K) (z : K) :
    z ∈ coordinateValues A coord ↔ ∃ v ∈ A, ∃ j, coord v j = z := by
  classical
  simp [coordinateValues]

/-- Coordinates which coincide are only counted once. -/
theorem coordinateValues_card_le (A : Finset V) (coord : V → κ → K) :
    (coordinateValues A coord).card ≤ A.card * Fintype.card κ := by
  classical
  exact Finset.card_image_le.trans_eq (by simp)

variable [Fintype R] [Fintype U]

/-- The number of labelled scalar coordinates of the distinct host vertices. -/
theorem card_vertexUnion_coordinates (I : Finset ι) (f : ι → R ⊕ U ↪ V) (w : R → V)
    (hw : ∀ i ∈ I, ∀ r, f i (Sum.inl r) = w r) (hwinj : Function.Injective w) :
    Fintype.card (vertexUnion I f w × κ) =
      Fintype.card κ * (Fintype.card R + (nonrootUnion I f).card) := by
  rw [Fintype.card_prod, Fintype.card_coe, card_vertexUnion I f w hw hwinj, Nat.mul_comm]

/-- The coordinate field of a rooted overlap can be generated by at most
`d * (r + u)` scalars when each host vertex has `d` coordinates. The actual
scalar values may repeat, including across the two tagged sides of a host. -/
theorem vertexUnion_coordinateValues_card_le
    (I : Finset ι) (f : ι → R ⊕ U ↪ V) (w : R → V) (coord : V → κ → K) :
    (coordinateValues (vertexUnion I f w) coord).card ≤
      Fintype.card κ * (Fintype.card R + (nonrootUnion I f).card) := by
  calc
    _ ≤ (vertexUnion I f w).card * Fintype.card κ := coordinateValues_card_le _ _
    _ ≤ (Fintype.card R + (nonrootUnion I f).card) * Fintype.card κ :=
      Nat.mul_le_mul_right _ (vertexUnion_card_le I f w)
    _ = _ := Nat.mul_comm _ _

end Coordinates

end RootedGraph
end Erdos571Proof

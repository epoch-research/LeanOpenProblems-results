import Submission.CircleColoring

/-!
# The remaining shadow-triangle estimate

These lemmas isolate, but do not supply, the missing estimate on triangles
whose three vertices do not lie on a unit circle. The designated triangles
are required to be edge-disjoint; this is not asserted for all shadow triangles.
-/

namespace OwnerExemptColoring

open UnitCircleBounds EuclideanGeometry

variable {V I : Type*}

/-- The graph containing every edge of every retained designated triple. -/
def shadowGraph (vertices : I → Finset V) (R : Finset I) : SimpleGraph V where
  Adj := ShadowEdge vertices R
  symm := ⟨by
    rintro a b ⟨hab, t, ht, ha, hb⟩
    exact ⟨hab.symm, t, ht, hb, ha⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

lemma isNClique_shadowGraph_iff (vertices : I → Finset V) (R : Finset I)
    (u : Finset V) :
    (shadowGraph vertices R).IsNClique 3 u ↔ IsShadowTriangle vertices R u := by
  constructor
  · intro h
    exact ⟨h.card_eq, h.isClique⟩
  · intro h
    exact ⟨h.2, h.1⟩

variable [Fintype V]

/-- All shadow triangles other than the co-unit-circular ones. -/
noncomputable def nonUnitCircleTriangles (pos : V → Plane)
    (vertices : I → Finset V) (R : Finset I) : Finset (Finset V) := by
  classical
  exact (shadowGraph vertices R).cliqueFinset 3 \ unitCircleTriangles pos vertices R

lemma mem_nonUnitCircleTriangles_iff (pos : V → Plane)
    (vertices : I → Finset V) (R : Finset I) (u : Finset V) :
    u ∈ nonUnitCircleTriangles pos vertices R ↔
      IsShadowTriangle vertices R u ∧
        ¬ ∃ c : Sphere Plane, c.radius = 1 ∧ ∀ v ∈ u, pos v ∈ c := by
  classical
  simp only [nonUnitCircleTriangles, Finset.mem_sdiff,
    SimpleGraph.mem_cliqueFinset_iff, isNClique_shadowGraph_iff,
    unitCircleTriangles, Finset.mem_filter]
  constructor
  · rintro ⟨hu, hn⟩
    refine ⟨hu, fun hc => hn ⟨?_, hu, hc⟩⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu.1⟩
  · rintro ⟨hu, hn⟩
    exact ⟨hu, fun h => hn h.2.2⟩

/-- Positive quadratic density of designated edge-disjoint triangles forces
many non-unit-circle triangles, after subtracting the proved quadratic bound
for co-unit-circular triangles. -/
lemma nonUnitCircleTriangles_lower_bound (pos : V → Plane)
    (vertices : I → Finset V) (R : Finset I) (T : Finset (Finset V)) (ε : ℝ)
    (hT : ∀ u ∈ T, IsShadowTriangle vertices R u)
    (hdis : (T : Set (Finset V)).Pairwise fun x y => (x ∩ y : Set V).Subsingleton)
    (hlarge : ε * (Fintype.card V : ℝ) ^ 2 ≤ T.card)
    (hgood : (unitCircleTriangles pos vertices R).card ≤ (Fintype.card V) ^ 2) :
    SimpleGraph.triangleRemovalBound ε * (Fintype.card V : ℝ) ^ 3 -
      (Fintype.card V : ℝ) ^ 2 ≤ (nonUnitCircleTriangles pos vertices R).card := by
  classical
  have hsub : T ⊆ (shadowGraph vertices R).cliqueFinset 3 := by
    intro u hu
    exact SimpleGraph.mem_cliqueFinset_iff.mpr
      ((isNClique_shadowGraph_iff vertices R u).mpr (hT u hu))
  have hbig : ε * (Fintype.card V ^ 2 : ℕ) ≤ (T.card : ℝ) := by
    simpa only [Nat.cast_pow] using hlarge
  have hall := (SimpleGraph.farFromTriangleFree_of_disjoint_triangles
    T hsub hdis hbig).le_card_cliqueFinset
  have hsplit : ((shadowGraph vertices R).cliqueFinset 3).card ≤
      (nonUnitCircleTriangles pos vertices R).card +
        (unitCircleTriangles pos vertices R).card :=
    Finset.card_le_card_sdiff_add_card
  have hsplitR : (((shadowGraph vertices R).cliqueFinset 3).card : ℝ) ≤
      (nonUnitCircleTriangles pos vertices R).card +
        (unitCircleTriangles pos vertices R).card := by exact_mod_cast hsplit
  have hgoodR : ((unitCircleTriangles pos vertices R).card : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast hgood
  linarith

/-- With the explicit large-size threshold, the forced number of non-unit
triangles is a positive cubic proportion. -/
lemma nonUnitCircleTriangles_cubic (pos : V → Plane)
    (vertices : I → Finset V) (R : Finset I) (T : Finset (Finset V)) (ε : ℝ)
    (hT : ∀ u ∈ T, IsShadowTriangle vertices R u)
    (hdis : (T : Set (Finset V)).Pairwise fun x y => (x ∩ y : Set V).Subsingleton)
    (hlarge : ε * (Fintype.card V : ℝ) ^ 2 ≤ T.card)
    (hgood : (unitCircleTriangles pos vertices R).card ≤ (Fintype.card V) ^ 2)
    (hn : 2 ≤ SimpleGraph.triangleRemovalBound ε * (Fintype.card V : ℝ)) :
    SimpleGraph.triangleRemovalBound ε / 2 * (Fintype.card V : ℝ) ^ 3 ≤
      (nonUnitCircleTriangles pos vertices R).card := by
  have h := nonUnitCircleTriangles_lower_bound pos vertices R T ε hT hdis hlarge hgood
  have hm := mul_le_mul_of_nonneg_right hn (sq_nonneg (Fintype.card V : ℝ))
  nlinarith

omit [Fintype V] in
/-- Distinct owner circles give distinct designated triples. -/
lemma designated_vertices_injective
    (pos : V → Plane) (hpos : Function.Injective pos)
    (vertices : I → Finset V) (owner : I → Sphere Plane)
    (hcard : ∀ t, (vertices t).card = 3)
    (hincident : ∀ t, ∀ v ∈ vertices t, pos v ∈ owner t)
    (hinj : Function.Injective owner) : Function.Injective vertices := by
  intro t u he
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card_iff.mp (by rw [hcard t]; decide)
  apply hinj
  apply circle_eq_of_three (hpos.ne hab) (hpos.ne hac) (hpos.ne hbc)
    (hincident t a ha) (hincident t b hb) (hincident t c hc)
  · exact hincident u a (he ▸ ha)
  · exact hincident u b (he ▸ hb)
  · exact hincident u c (he ▸ hc)

/-- Combining the geometric coloring theorem and triangle removal: a large
linear family of designated triples has a retained shadow with cubically many
triangles that do not lie on unit circles. The existence of such triangles is
not a contradiction; an independent upper bound remains necessary. -/
theorem exists_retained_many_nonUnitCircleTriangles [Fintype I]
    (pos : V → Plane) (hpos : Function.Injective pos)
    (vertices : I → Finset V) (owner : I → Sphere Plane)
    (hcard : ∀ t, (vertices t).card = 3)
    (hrad : ∀ t, (owner t).radius = 1)
    (hincident : ∀ t, ∀ v ∈ vertices t, pos v ∈ owner t)
    (hinj : Function.Injective owner)
    (hlinear : ∀ t u, t ≠ u →
      ((vertices t : Set V) ∩ (vertices u : Set V)).Subsingleton)
    (ε : ℝ) (hlarge : ε * (Fintype.card V : ℝ) ^ 2 ≤ Fintype.card I)
    (hn : 2 ≤ SimpleGraph.triangleRemovalBound (ε / 8) * (Fintype.card V : ℝ)) :
    ∃ (χ : Coloring (Sphere Plane) V) (R : Finset I),
      Fintype.card I ≤ 8 * R.card ∧
      (∀ t ∈ R, UnitSurvives pos vertices owner χ t) ∧
      SimpleGraph.triangleRemovalBound (ε / 8) / 2 * (Fintype.card V : ℝ) ^ 3 ≤
        (nonUnitCircleTriangles pos vertices R).card := by
  classical
  obtain ⟨χ, R, hsize, hsurvive, hgood⟩ :=
    exists_unitCircle_owner_exempt pos hpos vertices owner hcard hrad hincident hinj
  refine ⟨χ, R, hsize, hsurvive, ?_⟩
  let T := R.image vertices
  have hv := designated_vertices_injective pos hpos vertices owner hcard hincident hinj
  have hTcard : T.card = R.card := Finset.card_image_of_injective R hv
  have hT : ∀ u ∈ T, IsShadowTriangle vertices R u := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    exact retained_isShadowTriangle vertices R ht (hcard t)
  have hdis : (T : Set (Finset V)).Pairwise fun x y => (x ∩ y : Set V).Subsingleton := by
    intro x hx y hy hxy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    exact hlinear t u (fun he => hxy (congrArg vertices he))
  have hsizeR : (Fintype.card I : ℝ) ≤ 8 * (R.card : ℝ) := by
    exact_mod_cast hsize
  have hlargeR : ε / 8 * (Fintype.card V : ℝ) ^ 2 ≤ (T.card : ℝ) := by
    rw [hTcard]
    nlinarith
  have hgood' : (unitCircleTriangles pos vertices R).card ≤ (Fintype.card V) ^ 2 :=
    hgood.trans (by simpa only [pow_two] using
      Nat.mul_le_mul_left (Fintype.card V) (Nat.sub_le (Fintype.card V) 1))
  exact nonUnitCircleTriangles_cubic pos vertices R T (ε / 8) hT hdis hlargeR hgood' hn

end OwnerExemptColoring

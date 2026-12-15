import Submission.HN.PairCutSmall
import Submission.HN.PairCutSimplex

/-! # Global projection to the surviving triangle

A nontree surviving graph is either a triangle or that triangle with a
pendant edge. The projection is a total map on all five labels, so it also
acts on approximate label loops outside the local ceiling. On the surviving
graph it is homotopic to the identity after reinclusion, by sliding the
pendant edge. The projection creates no new triangle edges locally.
-/

open Set Function ContinuousMap HN.PairCut

namespace HN.Rim

noncomputable section

/-- The full graph on all five labels, in barycentric coordinates. -/
abbrev globalSkeleton : Set (Label → ℝ) := skeleton (⊤ : SimpleGraph Label)

/-- The geometric boundary of a standard triangle, in barycentric coordinates. -/
abbrev triangleSkeleton : Set (Fin 3 → ℝ) := skeleton (⊤ : SimpleGraph (Fin 3))

abbrev survivingSkeleton (P : Paint) (p : ℂ) : Set (P.labels p → ℝ) :=
  skeleton (survivingGraph P p)

/-- Zero extension from the surviving palette to all five labels. -/
def includeSurviving (P : Paint) (p : ℂ) : C(survivingSkeleton P p, globalSkeleton) :=
  skeletonMap Subtype.val (respects_top (survivingGraph P p) _)

/-- Includes the triangle on the given three labels in the full label graph. -/
def includeTriangle (e : Fin 3 → Label) : C(triangleSkeleton, globalSkeleton) :=
  skeletonMap e (respects_top ⊤ e)

/-- A total label projection gives a continuous map on the whole label graph. -/
def projectTriangle (π : Label → Fin 3) : C(globalSkeleton, triangleSkeleton) :=
  skeletonMap π (respects_top ⊤ π)

/-- A local triangle and a globally defined projection. The exact-edge field says that
a triangle edge with two distinct projected endpoints comes only from those two original
triangle vertices, not from the pendant vertex. -/
structure TriangleReduction (P : Paint) (p : ℂ) where
  embed : Fin 3 ↪ Label
  project : Label → Fin 3
  left_inv : LeftInverse project embed
  root : ∀ a, embed a ∈ P.labels p
  survives : ∀ a b, a ≠ b → ({embed a,embed b} : Finset Label) ∉ rootMenu P p
  exact_edge : ∀ a b : P.labels p, (survivingGraph P p).Adj a b → project a.val ≠ project b.val →
    embed (project a.val) = a.val ∧ embed (project b.val) = b.val
  homotopic_inclusion : (includeSurviving P p).Homotopic
    ((includeTriangle embed).comp ((projectTriangle project).comp (includeSurviving P p)))

private def tripleIndex (l r : Label) (a : Label) : Fin 3 := if a = l then 0 else if a = r then 1 else 2

private def tripleLabels (l r h : Label) (hlr : l ≠ r) (hlh : l ≠ h) (hrh : r ≠ h) : Fin 3 ↪ Label :=
  ⟨![l,r,h], by
    intro a b he
    fin_cases a <;> fin_cases b <;> simp_all [hlr.symm, hlh.symm, hrh.symm]⟩

@[simp] private theorem coe_tripleLabels (l r h : Label) (hlr : l ≠ r) (hlh : l ≠ h) (hrh : r ≠ h) :
    ⇑(tripleLabels l r h hlr hlh hrh) = ![l,r,h] := rfl

private theorem tripleIndex_leftInverse {l r h : Label} (hlr : l ≠ r) (hlh : l ≠ h) (hrh : r ≠ h) :
    LeftInverse (tripleIndex l r) (tripleLabels l r h hlr hlh hrh) := by
  intro a
  fin_cases a <;> simp [tripleIndex, hlr.symm, hlh.symm, hrh.symm]

private theorem tripleLabels_index {l r h : Label} (hlr : l ≠ r) (hlh : l ≠ h) (hrh : r ≠ h)
    {a : Label} (ha : a = l ∨ a = r ∨ a = h) : tripleLabels l r h hlr hlh hrh (tripleIndex l r a) = a := by
  rcases ha with rfl | rfl | rfl <;> simp [tripleIndex, hlr.symm, hlh.symm, hrh.symm]

private theorem homotopic_triangle_of_vertex_factor {P : Paint} {p : ℂ} (e : Fin 3 → Label)
    (π : Label → Fin 3) (f : P.labels p → P.labels p)
    (hf : PairCut.Respects (survivingGraph P p) (survivingGraph P p) f)
    (hh : (ContinuousMap.id (survivingSkeleton P p)).Homotopic (skeletonMap f hf))
    (h : ∀ a : P.labels p, e (π a.val) = (f a).val) :
    (includeSurviving P p).Homotopic
      ((includeTriangle e).comp ((projectTriangle π).comp (includeSurviving P p))) := by
  have he : (includeSurviving P p).comp (skeletonMap f hf) =
      (includeTriangle e).comp ((projectTriangle π).comp (includeSurviving P p)) := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change push (Subtype.val : P.labels p → Label) (push f x.val) =
      push e (push π (push (Subtype.val : P.labels p → Label) x.val))
    simp only [push_comp]
    exact congrArg (fun g ↦ push g x.val) (funext fun a ↦ (h a).symm)
  have hcomp := (ContinuousMap.Homotopic.refl (includeSurviving P p)).comp hh
  simpa only [ContinuousMap.comp_id, he] using hcomp

private theorem triangleReduction_of_card_three (P : Paint) {p : ℂ} (h3 : (P.labels p).card = 3)
    (hM : rootMenu P p = ∅) : Nonempty (TriangleReduction P p) := by
  obtain ⟨l,r,h,hlr,hlh,hrh,hL⟩ := Finset.card_eq_three.mp h3
  let e := tripleLabels l r h hlr hlh hrh
  let π := tripleIndex l r
  have hroot (a : Fin 3) : e a ∈ P.labels p := by
    rw [hL]
    fin_cases a <;> simp [e]
  have hId (a : P.labels p) : e (π a.val) = a.val := by
    apply tripleLabels_index hlr hlh hrh
    have ha : a.val ∈ ({l,r,h} : Finset Label) := hL ▸ a.property
    simpa only [Finset.mem_insert, Finset.mem_singleton] using ha
  refine ⟨⟨e,π,tripleIndex_leftInverse hlr hlh hrh,hroot,fun _ _ _ ↦ by simp [hM],
    fun a b _ _ ↦ ⟨hId a,hId b⟩,?_⟩⟩
  apply homotopic_triangle_of_vertex_factor e π id (fun _ _ h ↦ Or.inr h) _ hId
  rw [skeletonMap_id]

private theorem triangleReduction_of_triangleLeaf {P : Paint} {p : ℂ} (T : TriangleLeafMenu P p) :
    Nonempty (TriangleReduction P p) := by
  let e := tripleLabels T.left T.right T.hub T.left_ne_right T.hub_ne_left.symm T.hub_ne_right.symm
  let π := tripleIndex T.left T.right
  let l : P.labels p := ⟨T.leaf, by rw [T.labels_eq]; simp⟩
  let h : P.labels p := ⟨T.hub, by rw [T.labels_eq]; simp⟩
  have hroot (a : Fin 3) : e a ∈ P.labels p := by
    rw [T.labels_eq]
    fin_cases a <;> simp [e]
  have hnotLeaf (a : Fin 3) : e a ≠ T.leaf := by
    fin_cases a <;> simp [e, T.leaf_ne_left.symm, T.leaf_ne_right.symm, T.leaf_ne_hub.symm]
  have hsurv (a b : Fin 3) (hab : a ≠ b) : ({e a,e b} : Finset Label) ∉ rootMenu P p := by
    let u : P.labels p := ⟨e a,hroot a⟩
    let v : P.labels p := ⟨e b,hroot b⟩
    have hadj := (T.adj_iff u v).mpr ⟨e.injective.ne hab, Or.inl ⟨hnotLeaf a,hnotLeaf b⟩⟩
    exact ((survivingGraph_adj P p u v).1 hadj).2
  have hlh : (survivingGraph P p).Adj l h :=
    (T.adj_iff l h).2 ⟨T.leaf_ne_hub, Or.inr (Or.inr rfl)⟩
  have hUnique (a : P.labels p) (ha : (survivingGraph P p).Adj l a) : a = h := by
    rcases ((T.adj_iff l a).mp ha).2 with hn | he | he
    · exact (hn.1 rfl).elim
    · exact (T.leaf_ne_hub he).elim
    · exact Subtype.ext he
  have hverts (a : P.labels p) : a.val = T.leaf ∨ a.val = T.hub ∨ a.val = T.left ∨ a.val = T.right := by
    have ha : a.val ∈ ({T.leaf,T.hub,T.left,T.right} : Finset Label) := T.labels_eq ▸ a.property
    simpa only [Finset.mem_insert, Finset.mem_singleton] using ha
  have hf (a : P.labels p) : e (π a.val) = (collapseLeaf l h a).val := by
    by_cases ha : a = l
    · rw [ha]
      simp [e, π, l, h, tripleIndex, collapseLeaf, T.leaf_ne_left, T.leaf_ne_right]
    have han : a.val ≠ T.leaf := fun he ↦ ha (Subtype.ext he)
    simp only [collapseLeaf, if_neg ha]
    rcases (hverts a).resolve_left han with he | he | he
    · exact tripleLabels_index T.left_ne_right T.hub_ne_left.symm T.hub_ne_right.symm (Or.inr (Or.inr he))
    · exact tripleLabels_index T.left_ne_right T.hub_ne_left.symm T.hub_ne_right.symm (Or.inl he)
    · exact tripleLabels_index T.left_ne_right T.hub_ne_left.symm T.hub_ne_right.symm (Or.inr (Or.inl he))
  have hExact (a b : P.labels p) (hab : (survivingGraph P p).Adj a b) (hne : π a.val ≠ π b.val) :
      e (π a.val) = a.val ∧ e (π b.val) = b.val := by
    have hπ : π l.val = π h.val := by
      simp [π, l, h, tripleIndex, T.leaf_ne_left, T.leaf_ne_right, T.hub_ne_left, T.hub_ne_right]
    have ha : a ≠ l := by
      intro he
      subst a
      exact hne (by rw [hUnique b hab, hπ])
    have hb : b ≠ l := by
      intro he
      subst b
      exact hne (by rw [hUnique a hab.symm, hπ])
    simpa only [collapseLeaf, if_neg ha, if_neg hb] using And.intro (hf a) (hf b)
  exact ⟨⟨e,π,tripleIndex_leftInverse T.left_ne_right T.hub_ne_left.symm T.hub_ne_right.symm,
    hroot,hsurv,hExact,homotopic_triangle_of_vertex_factor e π (collapseLeaf l h) (respects_collapseLeaf hUnique)
    (homotopic_collapseLeaf hlh hUnique) hf⟩⟩

/-- Every nontree surviving graph has a triangle reduction with a total label projection. -/
theorem exists_triangleReduction (P : Paint) {p : ℂ} (hNT : ¬ (survivingGraph P p).IsTree) :
    Nonempty (TriangleReduction P p) := by
  have hle := P.labels_card_le_four p
  have hgt : 2 < (P.labels p).card := by
    by_contra! h
    exact hNT (survivingGraph_isTree_of_card_le_two P h)
  have hc : (P.labels p).card = 3 ∨ (P.labels p).card = 4 := by omega
  rcases hc with h₃ | h₄
  · exact triangleReduction_of_card_three P h₃ (Set.not_nonempty_iff_eq_empty.mp
      (mt (survivingGraph_isTree_iff_of_card_three P h₃).mpr hNT))
  · obtain ⟨T⟩ := (fourfold_tree_or_triangleLeaf P h₄).resolve_left hNT
    exact triangleReduction_of_triangleLeaf T

/-- The total projection is a left inverse to the triangle inclusion. -/
theorem TriangleReduction.projection_inclusion {P : Paint} {p : ℂ} (T : TriangleReduction P p) :
    (projectTriangle T.project).comp (includeTriangle T.embed) = ContinuousMap.id triangleSkeleton := by
  change (skeletonMap T.project (respects_top ⊤ T.project)).comp
    (skeletonMap T.embed (respects_top ⊤ T.embed)) = _
  rw [skeletonMap_comp_eq _ _ (respects_top ⊤ id) (funext T.left_inv), skeletonMap_id]

/-- A surviving graph map is null in the whole label graph if and only if its projected
triangle map is null. The forward implication also works for homotopies outside the local palette. -/
theorem TriangleReduction.nullhomotopic_iff_projection {P : Paint} {p : ℂ} (T : TriangleReduction P p)
    {X : Type*} [TopologicalSpace X] (f : C(X, survivingSkeleton P p)) :
    ((includeSurviving P p).comp f).Nullhomotopic ↔
      ((projectTriangle T.project).comp ((includeSurviving P p).comp f)).Nullhomotopic := by
  constructor
  · exact fun h ↦ h.comp_right (projectTriangle T.project)
  · intro h
    have hh : ((includeSurviving P p).comp f).Homotopic
        ((includeTriangle T.embed).comp ((projectTriangle T.project).comp ((includeSurviving P p).comp f))) := by
      simpa only [ContinuousMap.comp_assoc] using (T.homotopic_inclusion.comp (Homotopic.refl f))
    obtain ⟨y,hy⟩ := h.comp_right (includeTriangle T.embed)
    exact ⟨y,hh.trans hy⟩

/-- Omission of a surviving triangle edge in the local graph is preserved by the projection.
The pendant edge, when present, projects to a vertex rather than to a second triangle edge. -/
theorem TriangleReduction.project_omits_edge {P : Paint} {p : ℂ} (T : TriangleReduction P p)
    {a b : Fin 3} (hab : a ≠ b) {w : survivingSkeleton P p}
    (h : ¬ (0 < (includeSurviving P p w).val (T.embed a) ∧
      0 < (includeSurviving P p w).val (T.embed b))) :
    ¬ (0 < (projectTriangle T.project (includeSurviving P p w)).val a ∧
      0 < (projectTriangle T.project (includeSurviving P p w)).val b) := by
  rintro ⟨ha,hb⟩
  change 0 < push T.project (push (Subtype.val : P.labels p → Label) w.val) a at ha
  change 0 < push T.project (push (Subtype.val : P.labels p → Label) w.val) b at hb
  rw [push_comp] at ha hb
  obtain ⟨u,hu,huw⟩ := exists_of_push_pos ha
  obtain ⟨v,hv,hvw⟩ := exists_of_push_pos hb
  change T.project u.val = a at hu
  change T.project v.val = b at hv
  have hp : T.project u.val ≠ T.project v.val := by rwa [hu,hv]
  have hne : u ≠ v := fun he ↦ hp (congrArg (fun g : P.labels p ↦ T.project g.val) he)
  have hAdj := ((mem_skeleton_iff (survivingGraph P p) w.val).mp w.property).2.2 u v hne huw hvw
  obtain ⟨h₁,h₂⟩ := T.exact_edge u v hAdj hp
  rw [hu] at h₁
  rw [hv] at h₂
  apply h
  exact ⟨h₁ ▸ push_pos_of (f := Subtype.val) w.property.1.1 huw,
    h₂ ▸ push_pos_of (f := Subtype.val) w.property.1.1 hvw⟩

end
end HN.Rim

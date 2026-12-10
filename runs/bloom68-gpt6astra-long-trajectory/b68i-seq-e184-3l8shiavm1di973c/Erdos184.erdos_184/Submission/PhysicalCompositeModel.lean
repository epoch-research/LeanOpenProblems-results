import Submission.EdgePathExpansion
import Submission.PhysicalPathCover

/-!
# A physical composite matching and actual helper spokes

The geometric input is an internally disjoint path realization of the
mandatory matching, together with actual ambient edges for the permitted
terminal-helper incidences. Branch vertices embed `Sum T U`, so helpers
cannot collide with terminals or with composite interiors. Extra ambient
edges are allowed; no claim is made that the chosen paths are induced.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open SimpleGraph PhysicalEdgeExpansion

namespace PhysicalPathCover

variable {T U V : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

/-- Legitimate geometric input, independent of the chosen cover state.
`mandatory` realizes just the fixed matching, not a path-cover conclusion.
All incidence spokes are genuine single edges of the ambient graph. -/
structure CompositeFamily (M : Matching T) (B : T → U → Prop) (H : SimpleGraph V) where
  mandatory : EdgePathModel (M.graph (fun _ : U => ∅)) H
  spoke : ∀ t v, B t v →
    H.Adj (mandatory.vertex (.inl t)) (mandatory.vertex (.inr v))

namespace CompositeFamily

variable {M : Matching T} {B : T → U → Prop} {H : SimpleGraph V}
variable (D : CompositeFamily M B H)

abbrev vertex : Sum T U ↪ V := D.mandatory.vertex

/-- The composite oriented from `t` to its distinct mate. -/
def composite (t : T) : H.Walk (D.vertex (.inl t)) (D.vertex (.inl (M.mate t))) :=
  D.mandatory.edgePath (M.mandatory_edge _ t)

theorem composite_isPath (t : T) : (D.composite t).IsPath :=
  D.mandatory.simple _

theorem composite_endpoints_ne (t : T) : D.vertex (.inl t) ≠ D.vertex (.inl (M.mate t)) :=
  D.vertex.injective.ne (fun h => M.fixedPointFree t (Sum.inl_injective h).symm)

theorem composite_not_nil (t : T) : ¬(D.composite t).Nil :=
  Walk.not_nil_of_ne (D.composite_endpoints_ne t)

@[simp] theorem vertex_mem_composite (t : T) (x : Sum T U) :
    D.vertex x ∈ (D.composite t).support ↔ x = .inl t ∨ x = .inl (M.mate t) :=
  D.mandatory.vertex_mem_edgePath _ _

/-- Reversing a mandatory pair changes no physical edge membership. -/
theorem composite_mate_edges (t : T) (e : Sym2 V) :
    e ∈ (D.composite (M.mate t)).edges ↔ e ∈ (D.composite t).edges := by
  exact D.mandatory.edgePath_edges_congr
    (M.mandatory_edge _ (M.mate t)) (M.mandatory_edge _ t)
    (by rw [M.involutive]; exact Sym2.eq_swap) e

/-- No physical helper spoke is an edge of any mandatory composite. -/
theorem spoke_not_composite (t t' : T) (v : U) :
    s(D.vertex (.inl t), D.vertex (.inr v)) ∉ (D.composite t').edges := by
  intro he
  have hv := (D.composite t').snd_mem_support_of_mem_edges he
  simp only [D.vertex_mem_composite, reduceCtorEq, or_self] at hv

/-- Extend the fixed composites by exactly the spokes selected by a state. -/
def stateEdgePath (s : State M B) :
    ∀ {x y : Sum T U}, s.graph.Adj x y → H.Walk (D.vertex x) (D.vertex y)
  | .inl _, .inl _, h => D.mandatory.edgePath h
  | .inl t, .inr v, h => (D.spoke t v (s.property.incidence v t h)).toWalk
  | .inr v, .inl t, h => (D.spoke t v (s.property.incidence v t h)).symm.toWalk
  | .inr _, .inr _, h => False.elim h

/-- Every admissible state has a genuine subdivision model in the ambient
graph. Simplicity and disjointness of expanded components are *theorems* of
this model, not fields assumed here. -/
def stateModel (s : State M B) : EdgePathModel s.graph H where
  vertex := D.vertex
  edgePath := D.stateEdgePath s
  simple := by
    intro x y h
    cases x <;> cases y
    · exact D.mandatory.simple (a := .inl _) (b := .inl _) h
    · exact (D.spoke _ _ (s.property.incidence _ _ h)).isPath_toWalk
    · exact (D.spoke _ _ (s.property.incidence _ _ h)).symm.isPath_toWalk
    · exact False.elim h
  reverse := by
    intro x y h
    cases x <;> cases y
    · exact D.mandatory.reverse (a := .inl _) (b := .inl _) h
    · rfl
    · rfl
    · exact False.elim h
  branch := by
    intro x y h z hz
    cases x <;> cases y
    · exact D.mandatory.branch (a := .inl _) (b := .inl _) h z hz
    · simpa [stateEdgePath, Adj.toWalk, D.vertex.injective.eq_iff] using hz
    · simpa [stateEdgePath, Adj.toWalk, D.vertex.injective.eq_iff] using hz
    · exact False.elim h
  disjoint := by
    intro x y a b h k hne
    cases x <;> cases y <;> cases a <;> cases b
    all_goals first
      | exact False.elim h
      | exact False.elim k
      | exact D.mandatory.disjoint (a := .inl _) (b := .inl _)
          (c := .inl _) (d := .inl _) h k hne
      | simp [stateEdgePath]

@[simp] theorem stateModel_vertex (s : State M B) (x : Sum T U) :
    (D.stateModel s).vertex x = D.vertex x := rfl

/-- Mandatory composites, as seen in the state model, have their original
physical edges without contraction or path extraction. -/
theorem stateModel_mandatory_edges (s : State M B) {t t' : T} (h : M.mate t = t')
    (e : Sym2 V) : e ∈ ((D.stateModel s).edgePath (a := .inl t) (b := .inl t') h).edges ↔
      e ∈ (D.composite t).edges := by
  exact D.mandatory.edgePath_edges_congr
    (a := .inl t) (b := .inl t') h (M.mandatory_edge _ t)
    (by rw [h]) e

/-- Helper edges stay single edges, in both traversal orientations. -/
@[simp] theorem stateModel_spoke_edges (s : State M B) {t : T} {v : U}
    (h : t ∈ s.val v) (e : Sym2 V) :
    e ∈ ((D.stateModel s).edgePath (a := .inl t) (b := .inr v) h).edges ↔
      e = s(D.vertex (.inl t), D.vertex (.inr v)) := by
  simp [stateModel, stateEdgePath, Adj.toWalk]

@[simp] theorem stateModel_spoke_reverse_edges (s : State M B) {t : T} {v : U}
    (h : t ∈ s.val v) (e : Sym2 V) :
    e ∈ ((D.stateModel s).edgePath (a := .inr v) (b := .inl t) h).edges ↔
      e = s(D.vertex (.inl t), D.vertex (.inr v)) := by
  simp [stateModel, stateEdgePath, Adj.toWalk, Sym2.eq_swap]

/-- Exactly the physical edge set that the expansion is required to use. -/
def SelectedEdge (s : State M B) (e : Sym2 V) : Prop :=
  (∃ t, e ∈ (D.composite t).edges) ∨
    ∃ t v, t ∈ s.val v ∧ e = s(D.vertex (.inl t), D.vertex (.inr v))

/-- A selected physical edge has exactly one abstract (undirected) edge owner. -/
theorem selectedEdge_iff_owned (s : State M B) (e : Sym2 V) :
    D.SelectedEdge s e ↔ ∃ source : Sym2 (Sum T U), (D.stateModel s).Owns source e := by
  constructor
  · rintro (⟨t, he⟩ | ⟨t, v, ht, rfl⟩)
    · refine ⟨s(.inl t, .inl (M.mate t)), ?_⟩
      exact ((D.stateModel s).owns_edge_iff (M.mandatory_edge _ t) e).mpr he
    · refine ⟨s(.inl t, .inr v), ?_⟩
      apply ((D.stateModel s).owns_edge_iff (x := .inl t) (y := .inr v) ht _).mpr
      exact (D.stateModel_spoke_edges s ht _).mpr rfl
  · rintro ⟨source, x, y, h, _, he⟩
    cases x with
    | inl t =>
      cases y with
      | inl t' => exact Or.inl ⟨t, (D.stateModel_mandatory_edges s h e).mp he⟩
      | inr v => exact Or.inr ⟨t, v, h, (D.stateModel_spoke_edges s h e).mp he⟩
    | inr v =>
      cases y with
      | inl t => exact Or.inr ⟨t, v, h, (D.stateModel_spoke_reverse_edges s h e).mp he⟩
      | inr _ => exact False.elim h

/-- Physical ownership is not ambiguous between composites, or between a
composite and a selected spoke, or between two selected spokes. -/
theorem selectedEdge_unique_owner (s : State M B) {e : Sym2 V} (he : D.SelectedEdge s e) :
    ∃! source : Sym2 (Sum T U), (D.stateModel s).Owns source e := by
  obtain ⟨source, hs⟩ := (D.selectedEdge_iff_owned s e).mp he
  exact ⟨source, hs, fun _ ht => (D.stateModel s).owns_unique ht hs⟩

/-- A physical terminal-helper edge is selected iff its particular spoke is
in the attachment table. Ambient availability alone is not enough. -/
@[simp] theorem selected_spoke_iff (s : State M B) (t : T) (v : U) :
    D.SelectedEdge s s(D.vertex (.inl t), D.vertex (.inr v)) ↔ t ∈ s.val v := by
  constructor
  · rintro (⟨t', ht⟩ | ⟨t', v', ht, he⟩)
    · exact (D.spoke_not_composite t t' v ht).elim
    · rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
      · have h₁ := Sum.inl_injective (D.vertex.injective h₁)
        have h₂ := Sum.inr_injective (D.vertex.injective h₂)
        simpa only [h₁, h₂] using ht
      · cases D.vertex.injective h₁
  · exact fun ht => Or.inr ⟨t, v, ht, rfl⟩

/-- Turn a terminal-indexed family into a matching-edge table. This only
changes dependent endpoint types using the matching equality. -/
def matchingPathTable (f : Sum T U ↪ V)
    (P : ∀ t, H.Walk (f (.inl t)) (f (.inl (M.mate t)))) :
    ∀ {x y : Sum T U}, (M.graph (fun _ : U => ∅)).Adj x y → H.Walk (f x) (f y)
  | .inl t, .inl _, h => (P t).copy rfl (congrArg (fun t => f (.inl t)) h)
  | .inl _, .inr _, h => False.elim (Finset.notMem_empty _ h)
  | .inr _, .inl _, h => False.elim (Finset.notMem_empty _ h)
  | .inr _, .inr _, h => False.elim h

/-- Convenience constructor from actual composites indexed by their terminal.
The hypotheses say only that these are simple reversible paths with interiors
outside all branch vertices and disjoint for different mandatory pairs.
There is no component, rotation, merging, or expansion hypothesis. -/
def ofComposites (f : Sum T U ↪ V)
    (P : ∀ t, H.Walk (f (.inl t)) (f (.inl (M.mate t))))
    (hp : ∀ t, (P t).IsPath)
    (hr : ∀ t, (P (M.mate t)).copy rfl
      (congrArg (fun t => f (.inl t)) (M.involutive t)) = (P t).reverse)
    (hb : ∀ t x, f x ∈ (P t).support → x = .inl t ∨ x = .inl (M.mate t))
    (hd : ∀ t t', t' ≠ t → t' ≠ M.mate t →
      Disjoint (interior (P t)) (interior (P t')))
    (hs : ∀ t v, B t v → H.Adj (f (.inl t)) (f (.inr v))) :
    CompositeFamily M B H where
  mandatory := {
    vertex := f
    edgePath := matchingPathTable f P
    simple := by
      intro x y h
      cases x <;> cases y
      · simpa [matchingPathTable] using hp _
      · exact (Finset.notMem_empty _ h).elim
      · exact (Finset.notMem_empty _ h).elim
      · exact False.elim h
    reverse := by
      intro x y h
      cases x with
      | inl t =>
        cases y with
        | inl t' =>
          change M.mate t = t' at h
          subst t'
          simpa [matchingPathTable] using hr t
        | inr _ => exact (Finset.notMem_empty _ h).elim
      | inr _ =>
        cases y
        · exact (Finset.notMem_empty _ h).elim
        · exact False.elim h
    branch := by
      intro x y h z hz
      cases x with
      | inl t =>
        cases y with
        | inl t' =>
          change M.mate t = t' at h
          subst t'
          exact hb t z (by simpa [matchingPathTable] using hz)
        | inr _ => exact (Finset.notMem_empty _ h).elim
      | inr _ =>
        cases y
        · exact (Finset.notMem_empty _ h).elim
        · exact False.elim h
    disjoint := by
      intro x y a b h k hne
      cases x <;> cases y <;> cases a <;> cases b
      all_goals first
        | exact (Finset.notMem_empty _ h).elim
        | exact (Finset.notMem_empty _ k).elim
        | exact False.elim h
        | exact False.elim k
        | skip
      rename_i t u t' u'
      change M.mate t = u at h
      change M.mate t' = u' at k
      subst u
      subst u'
      change Disjoint (interior (P t)) (interior (P t'))
      apply hd t t'
      · intro he
        subst t'
        exact hne rfl
      · intro he
        subst t'
        apply hne
        rw [M.involutive]
        exact Sym2.eq_swap }
  spoke := hs

/-- The constructor retains the given composite literally, including the
length-one case; it does not choose a different path with the same ends. -/
@[simp] theorem ofComposites_composite (f : Sum T U ↪ V)
    (P : ∀ t, H.Walk (f (.inl t)) (f (.inl (M.mate t))))
    (hp : ∀ t, (P t).IsPath)
    (hr : ∀ t, (P (M.mate t)).copy rfl
      (congrArg (fun t => f (.inl t)) (M.involutive t)) = (P t).reverse)
    (hb : ∀ t x, f x ∈ (P t).support → x = .inl t ∨ x = .inl (M.mate t))
    (hd : ∀ t t', t' ≠ t → t' ≠ M.mate t →
      Disjoint (interior (P t)) (interior (P t')))
    (hs : ∀ t v, B t v → H.Adj (f (.inl t)) (f (.inr v))) (t : T) :
    (ofComposites f P hp hr hb hd hs).composite t = P t := rfl

end CompositeFamily
end PhysicalPathCover

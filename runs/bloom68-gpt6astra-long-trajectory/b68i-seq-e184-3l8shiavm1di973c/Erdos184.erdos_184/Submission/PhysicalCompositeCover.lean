import Submission.PhysicalCompositeModel
import Submission.PhysicalPathCoverBound

/-!
# Expanding the actual component paths of a physical cover

The chosen source paths come from `State.exists_component_path`. Every
ambient path below is their literal edge-path expansion. This file proves
exact support/edge ownership and preserves the actual endpoint and path
counts. Isolated unused helpers are not counted. Extra ambient edges are
not silently selected.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open SimpleGraph PhysicalEdgeExpansion
open scoped Classical

namespace PhysicalPathCover

variable {T U V : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]
variable {M : Matching T} {B : T → U → Prop} {H : SimpleGraph V}

namespace State

/-- Endpoints and walks are chosen from the already proved component-path
theorem, rather than supplied as assumptions. -/
noncomputable def componentLeft (s : State M B) (t : T) : T :=
  Classical.choose (s.exists_component_path t)

noncomputable def componentRight (s : State M B) (t : T) : T :=
  Classical.choose (Classical.choose_spec (s.exists_component_path t))

theorem component_ends (s : State M B) (t : T) :
    s.componentLeft t ≠ s.componentRight t ∧
      s.componentLeft t ∈ s.endpoints ∧ s.componentRight t ∈ s.endpoints := by
  have h := Classical.choose_spec (Classical.choose_spec (s.exists_component_path t))
  exact ⟨h.1, h.2.1, h.2.2.1⟩

noncomputable def componentWalk (s : State M B) (t : T) :
    s.graph.Walk (.inl (s.componentLeft t)) (.inl (s.componentRight t)) :=
  Classical.choose
    (Classical.choose_spec (Classical.choose_spec (s.exists_component_path t))).2.2.2

theorem componentWalk_spec (s : State M B) (t : T) :
    (s.componentWalk t).IsPath ∧
      (∀ x, x ∈ (s.componentWalk t).support ↔ s.graph.Reachable (.inl t) x) ∧
      (∀ x y, (s.componentWalk t).toSubgraph.Adj x y ↔
        s.graph.Adj x y ∧ s.graph.Reachable (.inl t) x) :=
  Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (s.exists_component_path t))).2.2.2

theorem componentWalk_edges (s : State M B) (t : T) (x y : Sum T U) :
    s(x, y) ∈ (s.componentWalk t).edges ↔
      s.graph.Adj x y ∧ s.graph.Reachable (.inl t) x :=
  Walk.adj_toSubgraph_iff_mem_edges.symm.trans ((s.componentWalk_spec t).2.2 x y)

/-- The two chosen endpoints are exactly the two original component leaves. -/
theorem component_endsOf (s : State M B) (t : T) :
    s.endsOf t = {s.componentLeft t, s.componentRight t} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (s.mem_endsOf t _).mpr ⟨(s.component_ends t).2.1,
        ((s.componentWalk_spec t).2.1 _).mp (s.componentWalk t).start_mem_support⟩
    · have hx := Finset.mem_singleton.mp hx
      subst x
      exact (s.mem_endsOf t _).mpr ⟨(s.component_ends t).2.2,
        ((s.componentWalk_spec t).2.1 _).mp (s.componentWalk t).end_mem_support⟩
  · simp [s.endsOf_card, (s.component_ends t).1]

/-- Every terminal has a unique index for its counted component. -/
noncomputable def componentIndex (s : State M B) (t : T) : s.representatives :=
  ⟨s.path t, s.path_mem_representatives_all t⟩

theorem component_reachable_iff (s : State M B) (i : s.representatives) (t : T) :
    s.graph.Reachable (.inl i.val) (.inl t) ↔ s.path t = i.val := by
  rw [← s.path_eq_iff_reachable, s.path_representative i.property]
  exact eq_comm

theorem endpoint_iff_component_end (s : State M B) (t : T) :
    t ∈ s.endpoints ↔ ∃ i : s.representatives,
      t = s.componentLeft i.val ∨ t = s.componentRight i.val := by
  constructor
  · intro ht
    refine ⟨s.componentIndex t, ?_⟩
    have he : t ∈ s.endsOf (s.componentIndex t).val :=
      (s.mem_endsOf _ t).mpr ⟨ht, (s.reachable_path t).symm⟩
    simpa only [s.component_endsOf, Finset.mem_insert, Finset.mem_singleton] using he
  · rintro ⟨i, rfl | rfl⟩
    · exact (s.component_ends i.val).2.1
    · exact (s.component_ends i.val).2.2

theorem chosen_component_disjoint (s : State M B) {i j : s.representatives} (hij : i ≠ j) :
    List.Disjoint (s.componentWalk i.val).support (s.componentWalk j.val).support := by
  apply s.component_paths_disjoint (t := i.val) (t' := j.val)
    (p := s.componentWalk i.val) (q := s.componentWalk j.val)
  · simpa only [s.path_representative i.property, s.path_representative j.property]
      using (Subtype.val_injective.ne hij)
  · exact (s.componentWalk_spec i.val).2.1
  · exact (s.componentWalk_spec j.val).2.1

theorem component_index_card (s : State M B) : Fintype.card s.representatives = s.pathCount := by
  simp [pathCount]

end State

namespace CompositeFamily

variable (D : CompositeFamily M B H)

/-- The genuine ambient path belonging to a counted source component. -/
noncomputable def path (s : State M B) (i : s.representatives) :
    H.Walk (D.vertex (.inl (s.componentLeft i.val)))
      (D.vertex (.inl (s.componentRight i.val))) :=
  (D.stateModel s).expand (s.componentWalk i.val)

theorem path_isPath (s : State M B) (i : s.representatives) : (D.path s i).IsPath :=
  (D.stateModel s).expand_isPath (s.componentWalk_spec i.val).1

theorem path_endpoints_ne (s : State M B) (i : s.representatives) :
    D.vertex (.inl (s.componentLeft i.val)) ≠ D.vertex (.inl (s.componentRight i.val)) :=
  D.vertex.injective.ne (Sum.inl_injective.ne (s.component_ends i.val).1)

theorem path_not_nil (s : State M B) (i : s.representatives) : ¬(D.path s i).Nil :=
  Walk.not_nil_of_ne (D.path_endpoints_ne s i)

/-- Exact branch support: no extra helper or terminal is introduced. -/
@[simp] theorem vertex_mem_path (s : State M B) (i : s.representatives) (x : Sum T U) :
    D.vertex x ∈ (D.path s i).support ↔ s.graph.Reachable (.inl i.val) x :=
  ((D.stateModel s).vertex_mem_expand_support (s.componentWalk i.val) x).trans
    ((s.componentWalk_spec i.val).2.1 x)

/-- Different components have disjoint physical support, including composites'
interior vertices as well as all used helpers. -/
theorem paths_disjoint (s : State M B) {i j : s.representatives} (hij : i ≠ j) :
    List.Disjoint (D.path s i).support (D.path s j).support :=
  ((D.stateModel s).disjoint_expand_support_iff _ _).mpr (s.chosen_component_disjoint hij)

/-- Exact edge expansion with the source-component condition retained. -/
theorem mem_path_edges (s : State M B) (i : s.representatives) (e : Sym2 V) :
    e ∈ (D.path s i).edges ↔
      ∃ (x y : Sum T U) (h : s.graph.Adj x y),
        s.graph.Reachable (.inl i.val) x ∧ e ∈ ((D.stateModel s).edgePath h).edges := by
  constructor
  · intro he
    obtain ⟨x, y, h, he, hp⟩ :=
      ((D.stateModel s).mem_expand_edges (s.componentWalk i.val) e).mp he
    exact ⟨x, y, h, ((s.componentWalk_edges i.val x y).mp he).2, hp⟩
  · rintro ⟨x, y, h, hr, hp⟩
    exact ((D.stateModel s).mem_expand_edges (s.componentWalk i.val) e).mpr
      ⟨x, y, h, (s.componentWalk_edges i.val x y).mpr ⟨h, hr⟩, hp⟩

/-- Component-by-component physical edge ownership: every mandatory composite
is used in full, and only the selected spokes of that component occur. -/
theorem path_edges_exact (s : State M B) (i : s.representatives) (e : Sym2 V) :
    e ∈ (D.path s i).edges ↔
      (∃ t, s.path t = i.val ∧ e ∈ (D.composite t).edges) ∨
      ∃ t v, s.path t = i.val ∧ t ∈ s.val v ∧
        e = s(D.vertex (.inl t), D.vertex (.inr v)) := by
  rw [D.mem_path_edges]
  constructor
  · rintro ⟨x, y, h, hr, he⟩
    cases x with
    | inl t =>
      cases y with
      | inl t' => exact Or.inl ⟨t, (s.component_reachable_iff i t).mp hr,
          (D.stateModel_mandatory_edges s h e).mp he⟩
      | inr v => exact Or.inr ⟨t, v, (s.component_reachable_iff i t).mp hr, h,
          (D.stateModel_spoke_edges s h e).mp he⟩
    | inr v =>
      cases y with
      | inl t => exact Or.inr ⟨t, v, (s.component_reachable_iff i t).mp
          (hr.trans h.reachable), h, (D.stateModel_spoke_reverse_edges s h e).mp he⟩
      | inr _ => exact False.elim h
  · rintro (⟨t, ht, he⟩ | ⟨t, v, ht, hv, he⟩)
    · exact ⟨.inl t, .inl (M.mate t), M.mandatory_edge _ t,
        (s.component_reachable_iff i t).mpr ht, he⟩
    · exact ⟨.inl t, .inr v, hv, (s.component_reachable_iff i t).mpr ht,
        (D.stateModel_spoke_edges s hv e).mpr he⟩

/-- Every edge of every mandatory composite survives in its prescribed path. -/
theorem mandatory_edges_used (s : State M B) (t : T) {e : Sym2 V}
    (he : e ∈ (D.composite t).edges) : e ∈ (D.path s (s.componentIndex t)).edges :=
  (D.path_edges_exact s _ e).mpr (Or.inl ⟨t, rfl, he⟩)

/-- Global edge equality, not merely containment. -/
theorem mem_some_path_edges_iff (s : State M B) (e : Sym2 V) :
    (∃ i : s.representatives, e ∈ (D.path s i).edges) ↔ D.SelectedEdge s e := by
  constructor
  · rintro ⟨i, hi⟩
    rcases (D.path_edges_exact s i e).mp hi with ⟨t, _, he⟩ | ⟨t, v, _, ht, he⟩
    · exact Or.inl ⟨t, he⟩
    · exact Or.inr ⟨t, v, ht, he⟩
  · rintro (⟨t, he⟩ | ⟨t, v, ht, he⟩)
    · exact ⟨s.componentIndex t, D.mandatory_edges_used s t he⟩
    · exact ⟨s.componentIndex t, (D.path_edges_exact s _ e).mpr
        (Or.inr ⟨t, v, rfl, ht, he⟩)⟩

/-- Available but unselected helper spokes do not occur in any output path. -/
theorem spoke_used_iff (s : State M B) (t : T) (v : U) :
    (∃ i : s.representatives,
      s(D.vertex (.inl t), D.vertex (.inr v)) ∈ (D.path s i).edges) ↔ t ∈ s.val v :=
  (D.mem_some_path_edges_iff s _).trans (D.selected_spoke_iff s t v)

/-- A physical edge cannot belong to two different expanded components. -/
theorem path_edge_unique (s : State M B) {i j : s.representatives} {e : Sym2 V}
    (hi : e ∈ (D.path s i).edges) (hj : e ∈ (D.path s j).edges) : i = j := by
  classical
  by_contra hne
  induction e using Sym2.ind with | _ x y =>
    exact D.paths_disjoint s hne ((D.path s i).fst_mem_support_of_mem_edges hi)
      ((D.path s j).fst_mem_support_of_mem_edges hj)

theorem selected_edge_unique_path (s : State M B) {e : Sym2 V} (he : D.SelectedEdge s e) :
    ∃! i : s.representatives, e ∈ (D.path s i).edges := by
  obtain ⟨i, hi⟩ := (D.mem_some_path_edges_iff s e).mpr he
  exact ⟨i, hi, fun _ hj => D.path_edge_unique s hj hi⟩

/-- Exact ownership by both the component and the undirected source edge.
For a simple path every such physical edge also occurs exactly once. -/
theorem exact_edge_ownership (s : State M B) (e : Sym2 V) :
    D.SelectedEdge s e ↔ ∃! owner : s.representatives × Sym2 (Sum T U),
      e ∈ (D.path s owner.1).edges ∧
      owner.2 ∈ (s.componentWalk owner.1.val).edges ∧ (D.stateModel s).Owns owner.2 e := by
  constructor
  · intro he
    obtain ⟨i, hi, _⟩ := D.selected_edge_unique_path s he
    obtain ⟨source, hs, _⟩ := ((D.stateModel s).mem_expand_edges_iff_unique_owner
      (s.componentWalk i.val) e).mp hi
    refine ⟨(i, source), ⟨hi, hs⟩, ?_⟩
    rintro ⟨j, source'⟩ ⟨hj, _, hs'⟩
    exact Prod.ext (D.path_edge_unique s hj hi) ((D.stateModel s).owns_unique hs' hs.2)
  · rintro ⟨owner, ⟨he, _⟩, _⟩
    exact (D.mem_some_path_edges_iff s e).mp ⟨owner.1, he⟩

theorem path_edge_count [DecidableEq V] (s : State M B) (i : s.representatives)
    {e : Sym2 V} (he : e ∈ (D.path s i).edges) : (D.path s i).edges.count e = 1 :=
  (D.path_isPath s i).isTrail.count_edges_eq_one he

/-- Actual finite vertex supports of the output paths, not abstract labels. -/
noncomputable def physicalSupports (s : State M B) : Finset (Finset V) :=
  Finset.univ.image fun i : s.representatives => (D.path s i).support.toFinset

theorem physical_support_injective (s : State M B) :
    Function.Injective (fun i : s.representatives => (D.path s i).support.toFinset) := by
  intro i j he
  change (D.path s i).support.toFinset = (D.path s j).support.toFinset at he
  by_contra hne
  have hi := (D.path s i).start_mem_support
  have hj : D.vertex (.inl (s.componentLeft i.val)) ∈ (D.path s j).support := by
    exact List.mem_toFinset.mp (he ▸ List.mem_toFinset.mpr hi)
  exact D.paths_disjoint s hne hi hj

/-- The number of actual physical paths is unchanged by subdivision. -/
theorem physicalSupports_card (s : State M B) : (D.physicalSupports s).card = s.pathCount := by
  rw [physicalSupports, Finset.card_image_of_injective _ (D.physical_support_injective s),
    Finset.card_univ, s.component_index_card]

/-- The unchanged count is also the number of actual terminal-containing
source graph components, not a surrogate endpoint pairing. -/
theorem physicalSupports_card_components (s : State M B) :
    (D.physicalSupports s).card = s.terminalComponents.card :=
  (D.physicalSupports_card s).trans s.representatives_card_components

/-- The physical endpoint set read directly from the expanded walks. -/
noncomputable def physicalEndpoints (s : State M B) : Finset V :=
  Finset.univ.biUnion fun i : s.representatives =>
    {D.vertex (.inl (s.componentLeft i.val)), D.vertex (.inl (s.componentRight i.val))}

/-- Exact endpoint preservation, not just a numerical inequality. -/
theorem physicalEndpoints_eq (s : State M B) :
    D.physicalEndpoints s = s.endpoints.image (fun t => D.vertex (.inl t)) := by
  ext z
  simp only [physicalEndpoints, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨s.componentLeft i.val, (s.component_ends i.val).2.1, rfl⟩
    · exact ⟨s.componentRight i.val, (s.component_ends i.val).2.2, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨i, rfl | rfl⟩ := (s.endpoint_iff_component_end t).mp ht
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩

theorem physicalEndpoints_card (s : State M B) :
    (D.physicalEndpoints s).card = s.endpoints.card := by
  rw [D.physicalEndpoints_eq]
  exact Finset.card_image_of_injective _ (D.vertex.injective.comp Sum.inl_injective)

theorem endpoint_path_count (s : State M B) :
    (D.physicalEndpoints s).card = 2 * (D.physicalSupports s).card := by
  rw [D.physicalEndpoints_card, D.physicalSupports_card, State.pathCount, s.endpoints_card]

/-- The full support of every composite, not only its edge set, is retained. -/
theorem mandatory_support_used (s : State M B) (t : T) :
    (D.composite t).support ⊆ (D.path s (s.componentIndex t)).support := by
  apply (D.stateModel s).edgePath_support_subset_expand (s.componentWalk (s.path t))
    (M.mandatory_edge _ t)
  exact (s.componentWalk_edges (s.path t) _ _).mpr
    ⟨M.mandatory_edge _ t, (s.reachable_path t).symm⟩

/-- The physical helper vertices visited by the paths are *exactly* the used
helpers. An unused helper is not a singleton path or a composite interior. -/
theorem helper_used_iff (s : State M B) (v : U) :
    (∃ i : s.representatives, D.vertex (.inr v) ∈ (D.path s i).support) ↔ v ∈ s.used := by
  constructor
  · rintro ⟨i, hi⟩
    have hsource : Sum.inr v ∈ (s.componentWalk i.val).support :=
      ((s.componentWalk_spec i.val).2.1 _).mpr ((D.vertex_mem_path s i _).mp hi)
    have hn : ¬(s.componentWalk i.val).Nil :=
      Walk.not_nil_of_ne (Sum.inl_injective.ne (s.component_ends i.val).1)
    obtain ⟨e, he, hv⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hn).mp hsource
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hv
    have hadj := (s.componentWalk i.val).adj_of_mem_edges he
    cases x with
    | inl t => exact s.used_of_attachment hadj
    | inr _ => exact False.elim hadj
  · intro hv
    obtain ⟨t, ht⟩ := mem_used.mp hv
    refine ⟨s.componentIndex t, (D.vertex_mem_path s _ _).mpr ?_⟩
    exact (s.reachable_path t).symm.trans
      (show s.graph.Adj (.inl t) (.inr v) from ht).reachable

theorem unused_helper_absent (s : State M B) {v : U} (hv : v ∉ s.used)
    (i : s.representatives) : D.vertex (.inr v) ∉ (D.path s i).support :=
  fun hi => hv ((D.helper_used_iff s v).mp ⟨i, hi⟩)

/-- No terminal nonemptiness is needed anywhere: with empty terminals there
are no physical paths or physical endpoints, even if helpers are present. -/
theorem empty_terminals [IsEmpty T] (s : State M B) :
    D.physicalSupports s = ∅ ∧ D.physicalEndpoints s = ∅ := by
  constructor
  · apply Finset.card_eq_zero.mp
    rw [D.physicalSupports_card]
    simp [State.pathCount, s.empty_terminals.2.2]
  · rw [D.physicalEndpoints_eq, s.empty_terminals.2.1, Finset.image_empty]

/-- With no helpers the exact path count is the prescribed number of pairs. -/
theorem empty_helpers_count [IsEmpty U] (s : State M B) :
    (D.physicalSupports s).card = Fintype.card T / 2 := by
  rw [D.physicalSupports_card]
  have h := s.helper_count
  simpa [State.pathCount, Finset.eq_empty_of_isEmpty s.used] using h

/-- With no helpers the global output edge set is exactly the mandatory
composite edge set. -/
theorem empty_helpers_edges [IsEmpty U] (s : State M B) (e : Sym2 V) :
    (∃ i : s.representatives, e ∈ (D.path s i).edges) ↔
      ∃ t, e ∈ (D.composite t).edges := by
  rw [D.mem_some_path_edges_iff]
  simp [SelectedEdge]

end CompositeFamily
end PhysicalPathCover

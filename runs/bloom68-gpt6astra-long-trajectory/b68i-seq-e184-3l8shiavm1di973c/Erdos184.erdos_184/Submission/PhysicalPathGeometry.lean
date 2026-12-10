import Submission.PhysicalPathCover

/-!
# The counted objects are genuine open graph paths

Each terminal component is exactly the vertex and edge support of a
vertex-simple walk with distinct terminal endpoints. Representatives count
these actual components; the isolated unused helper vertices are excluded.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open SimpleGraph
open scoped BigOperators Classical

namespace PhysicalPathCover

variable {T U : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

namespace State

variable {M : Matching T} {B : T → U → Prop}

/-- For each terminal-containing component, exhibit a genuine simple open
walk whose vertices and edges are *exactly* that component. -/
theorem exists_component_path (s : State M B) (t : T) :
    ∃ e f : T, e ≠ f ∧ e ∈ s.endpoints ∧ f ∈ s.endpoints ∧
      ∃ p : s.graph.Walk (.inl e) (.inl f), p.IsPath ∧
        (∀ x, x ∈ p.support ↔ s.graph.Reachable (.inl t) x) ∧
        (∀ x y, p.toSubgraph.Adj x y ↔
          s.graph.Adj x y ∧ s.graph.Reachable (.inl t) x) := by
  obtain ⟨e, f, hef, hpair⟩ := Finset.card_eq_two.mp (s.endsOf_card t)
  have he : e ∈ s.endsOf t := by simp [hpair]
  have hf : f ∈ s.endsOf t := by simp [hpair]
  obtain ⟨he, hre⟩ := (s.mem_endsOf t e).mp he
  obtain ⟨hf, hrf⟩ := (s.mem_endsOf t f).mp hf
  obtain ⟨p, hp⟩ := (hre.symm.trans hrf).exists_isPath
  have hgeom := leaf_path_component p hp (by simpa using hef)
    ((s.terminal_degree_one e).mpr he) ((s.terminal_degree_one f).mpr hf)
    s.degree_le_two
  have hr (x : Sum T U) : s.graph.Reachable (.inl e) x ↔
      s.graph.Reachable (.inl t) x := ⟨hre.trans, hre.symm.trans⟩
  exact ⟨e, f, hef, he, hf, p, hp, fun x => (hgeom.1 x).trans (hr x),
    fun x y => (hgeom.2 x y).trans (and_congr_right fun _ => hr x)⟩

/-- All nontrivial components meet a terminal. An isolated helper is precisely
an unused helper, and cannot be silently counted as a path. -/
theorem nontrivial_component_has_terminal (s : State M B) {x y : Sum T U}
    (hxy : s.graph.Adj x y) : ∃ t : T, s.graph.Reachable x (.inl t) := by
  cases x with
  | inl t => exact ⟨t, .rfl⟩
  | inr v =>
    cases y with
    | inl t => exact ⟨t, hxy.reachable⟩
    | inr w => exact (M.graph_uu s.val v w hxy).elim

/-- The canonical chosen endpoint represents the component of every terminal,
not merely the component of endpoints. -/
lemma path_mem_representatives_all (s : State M B) (t : T) : s.path t ∈ s.representatives := by
  have h := s.path_mem_representatives (s.path_endpoint t)
  rwa [s.path_eq_of_reachable (s.reachable_path t).symm] at h

/-- The physical components counted in the cover, omitting unused helpers. -/
noncomputable def terminalComponents (s : State M B) : Finset s.graph.ConnectedComponent :=
  Finset.univ.image fun t : T => s.graph.connectedComponentMk (.inl t)

/-- The representative cardinality is the actual number of graph components
meeting the terminal set. -/
theorem representatives_card_components (s : State M B) :
    s.representatives.card = s.terminalComponents.card := by
  apply Finset.card_bij (fun t _ => s.graph.connectedComponentMk (.inl t))
  · intro t _
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
  · intro t ht t' ht' h
    have hpath := s.path_eq_of_reachable (ConnectedComponent.exact h)
    simpa [s.path_representative ht, s.path_representative ht'] using hpath
  · intro c hc
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨s.path t, s.path_mem_representatives_all t,
      ConnectedComponent.sound (s.reachable_path t).symm⟩

/-- Paths describing different representative components have disjoint actual
vertex supports, including their helpers. -/
theorem component_paths_disjoint (s : State M B) {t t' : T}
    (hne : s.path t ≠ s.path t') {e f e' f' : Sum T U}
    (p : s.graph.Walk e f) (q : s.graph.Walk e' f')
    (hp : ∀ x, x ∈ p.support ↔ s.graph.Reachable (.inl t) x)
    (hq : ∀ x, x ∈ q.support ↔ s.graph.Reachable (.inl t') x) :
    List.Disjoint p.support q.support := by
  intro x hxp hxq
  exact hne (s.path_eq_of_reachable (((hp x).mp hxp).trans ((hq x).mp hxq).symm))

/-- Empty helper tables have exactly the mandatory edges. This reachability
characterization also identifies the initial two-vertex components. -/
theorem initial_reachable (M : Matching T) (B : T → U → Prop) (t t' : T) :
    (initial M B).graph.Reachable (.inl t) (.inl t') ↔ t' = t ∨ t' = M.mate t := by
  constructor
  · intro hr
    have aux {x : Sum T U}
        (h : Relation.ReflTransGen (initial M B).graph.Adj (.inl t) x) :
        x = .inl t ∨ x = .inl (M.mate t) := by
      induction h with
      | refl => exact Or.inl rfl
      | @tail x y _ hxy ih =>
        rcases ih with rfl | rfl <;> cases y <;> simp_all [initial, M.involutive t]
    simpa using aux ((reachable_iff_reflTransGen _ _).mp hr)
  · rintro (rfl | rfl)
    · exact .rfl
    · exact (M.mandatory_edge _ t).reachable

/-- The number called `m` really is the edge count of the prescribed matching,
with the ambient helper vertices kept in place. -/
theorem initial_matching_edge_count (M : Matching T) (B : T → U → Prop) :
    (initial M B).graph.edgeFinset.card = Fintype.card T / 2 := by
  have hd := (initial M B).graph.sum_degrees_eq_twice_card_edges
  have ht (t : T) : (initial M B).graph.degree (.inl t) = 1 := by
    rw [(initial M B).degree_terminal]
    simp [initial]
  have hu (v : U) : (initial M B).graph.degree (.inr v) = 0 := by
    rw [(initial M B).degree_helper]
    simp [initial]
  simp only [Fintype.sum_sum_type, ht, hu, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, mul_zero, add_zero] at hd
  omega

end State

end PhysicalPathCover

import Submission.StarWindowReturnExceptional
import Submission.StarWindowColorInterface
import Submission.StarWindowAtomIncidence

/-!
# Literal extended original atoms

Both fresh return spokes are concatenated to the literal original walk. The
OTHER ORIGINAL PORT exclusion is used explicitly to prove simplicity. Normal
old ports become forbidden interiors, never endpoints. Fresh spokes avoid
all selected labels, all original selected-star edges, and every internal
reference supply. No path is extracted or shortened after the construction.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReturn
open StarWindowAtom StarWindowColor StarWindowFiniteKernel
variable {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H]
variable {G : SimpleGraph V} {S : Finset V}

/-- A cross edge cannot belong to ANY internal reference on these core names. -/
def InternalReferenceEdge (home : V → Option H) (e : Sym2 V) : Prop :=
  ∃ i x y, home x = some i ∧ home y = some i ∧ e = s(x, y)

lemma cross_not_internal {home : V → Option H} {x y : V} (h : home x ≠ home y) :
    ¬InternalReferenceEdge home s(x, y) := by
  rintro ⟨i, u, v, hu, hv, he⟩
  rcases Sym2.eq_iff.mp he with he | he
  · exact h ((he.1 ▸ hu).trans (he.2 ▸ hv).symm)
  · exact h ((he.1 ▸ hv).trans (he.2 ▸ hu).symm)

/-- The complete output data keeps the literal walk and exact finite edge ownership. -/
structure ExtendedAtom (home : V → Option H) (a : Shape V) where
  path : PhysicalPath G
  fresh : Finset (Sym2 V)
  edges_exact : path.walk.edges.toFinset = a.edges ∪ fresh
  vertices_bound : path.walk.support.length ≤ 6
  fresh_original : ∀ e ∈ fresh, e ∈ G.edgeSet
  fresh_avoids_selected : ∀ e ∈ fresh, ∀ v ∈ S, v ∉ e
  fresh_outside_references : ∀ e ∈ fresh, ¬InternalReferenceEdge home e
  endpoints_unselected : Disjoint path.endpoints S

namespace ExtendedAtom
variable {home : V → Option H} {a : Shape V} (E : ExtendedAtom (G := G) (S := S) home a)

lemma fresh_disjoint_original : Disjoint E.fresh (originalEdges G S) := by
  apply Finset.disjoint_left.mpr
  intro e he ho
  obtain ⟨_, v, hv, hve⟩ := (mem_originalEdges G S e).mp ho
  exact E.fresh_avoids_selected e he v hv hve

lemma original_edges_retained {e : Sym2 V} (he : e ∈ a.edges) : e ∈ E.path.walk.edges := by
  apply List.mem_toFinset.mp
  rw [E.edges_exact]
  exact Finset.mem_union_left _ he

/-- Frozen normal old-port shadows and both returned endpoint labels. -/
def mask (U : Finset V) : Finset V := atomMask U a.left a.right E.path.first E.path.last
lemma mask_card (U : Finset V) : (E.mask U).card ≤ 4 := atomMask_card_le_four _ _ _ _ _
end ExtendedAtom

/-- An unextended internal original atom is already a physical path. -/
def internalExtension (home : V → Option H) (a : Shape V) (ha : a.Valid G S) :
    ExtendedAtom (G := G) (S := S) home a where
  path := ⟨a.left, a.right, a.walk ha, a.walk_isPath ha⟩
  fresh := ∅
  edges_exact := by simp [Shape.walk_edges, Shape.edges]
  vertices_bound := by rw [Shape.walk_support]; cases a <;> simp [Shape.vertices]
  fresh_original := by simp
  fresh_avoids_selected := by simp
  fresh_outside_references := by simp
  endpoints_unselected := a.ports_unselected ha

lemma target_not_original (a : Shape V) (ha : a.Valid G S) {x : V}
    (hxS : x ∉ S) (hxL : x ≠ a.left) (hxR : x ≠ a.right) : x ∉ a.vertices := by
  intro hx
  have hxfin : x ∈ a.vertices.toFinset := List.mem_toFinset.mpr hx
  cases a with
  | one l v r =>
    have hv := ha.2.2.2.1
    simp only [Shape.vertices, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · exact hxL h
    · exact hxS (h.symm ▸ hv)
    · exact hxR h
  | two l v w r =>
    have hv := ha.2.2.2.2.1
    have hw := ha.2.2.2.2.2.1
    simp only [Shape.vertices, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h
    · exact hxL h
    · exact hxS (h.symm ▸ hv)
    · exact hxS (h.symm ▸ hw)
    · exact hxR h

/-- No reachability or path-existence field: this is the two-spoke literal walk. -/
def doubleWalk (a : Shape V) (ha : a.Valid G S) {u v : V}
    (hu : G.Adj a.left u) (hv : G.Adj a.right v) : G.Walk u v :=
  .cons hu.symm ((a.walk ha).concat hv)

lemma doubleWalk_support (a : Shape V) (ha : a.Valid G S) {u v : V}
    (hu : G.Adj a.left u) (hv : G.Adj a.right v) :
    (doubleWalk a ha hu hv).support = u :: (a.vertices ++ [v]) := by
  simp [doubleWalk, Shape.walk_support]

lemma doubleWalk_edges (a : Shape V) (ha : a.Valid G S) {u v : V}
    (hu : G.Adj a.left u) (hv : G.Adj a.right v) :
    (doubleWalk a ha hu hv).edges = s(u, a.left) :: (a.edgeList ++ [s(a.right, v)]) := by
  simp [doubleWalk, Shape.walk_edges]

/-- Exact physical extension of a one- or two-center original atom. -/
def doubleExtension (home : V → Option H) (a : Shape V) (ha : a.Valid G S) {u v : V}
    (hu : G.Adj a.left u) (hv : G.Adj a.right v)
    (huS : u ∉ S) (hvS : v ∉ S)
    (huOther : u ≠ a.right) (hvOther : v ≠ a.left) (huv : u ≠ v)
    (huCross : home a.left ≠ home u) (hvCross : home a.right ≠ home v) :
    ExtendedAtom (G := G) (S := S) home a where
  path := {
    first := u
    last := v
    walk := doubleWalk a ha hu hv
    simple := by
      have hun := target_not_original a ha huS hu.ne.symm huOther
      have hvn := target_not_original a ha hvS hvOther hv.ne.symm
      rw [Walk.isPath_def, doubleWalk_support]
      simp only [List.nodup_cons, List.mem_append, List.mem_singleton, not_or]
      refine ⟨⟨hun, huv⟩, ?_⟩
      rw [List.nodup_append]
      exact ⟨a.valid_nodup ha, by simp, by simpa using (show ∀ z ∈ a.vertices, z ≠ v from fun z hz he => hvn (he ▸ hz))⟩
  }
  fresh := {s(a.left, u), s(a.right, v)}
  edges_exact := by
    rw [doubleWalk_edges]
    ext e
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton,
      Shape.edges, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rw [show s(u, a.left) = s(a.left, u) from Sym2.eq_swap]
    tauto
  vertices_bound := by rw [doubleWalk_support]; cases a <;> simp [Shape.vertices]
  fresh_original := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact G.mem_edgeSet.mpr hu
    · rw [Finset.mem_singleton] at he; subst e; exact G.mem_edgeSet.mpr hv
  fresh_avoids_selected := by
    intro e he z hz hez
    have hports := a.ports_unselected ha
    have hl : a.left ∉ S := fun hh => Finset.disjoint_left.mp hports (by simp [Shape.ports]) hh
    have hr : a.right ∉ S := fun hh => Finset.disjoint_left.mp hports (by simp [Shape.ports]) hh
    rcases Finset.mem_insert.mp he with rfl | he
    · have hh : z = a.left ∨ z = u := by simpa only [Sym2.mem_iff] using hez
      rcases hh with h | h
      · exact hl (h ▸ hz)
      · exact huS (h ▸ hz)
    · rw [Finset.mem_singleton] at he; subst e
      have hh : z = a.right ∨ z = v := by simpa only [Sym2.mem_iff] using hez
      rcases hh with h | h
      · exact hr (h ▸ hz)
      · exact hvS (h ▸ hz)
  fresh_outside_references := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact cross_not_internal huCross
    · rw [Finset.mem_singleton] at he; subst e; exact cross_not_internal hvCross
  endpoints_unselected := by
    change Disjoint ({u, v} : Finset V) S
    simp [huS, hvS]

/-- Both old ports are strict interiors after returning BOTH of them. -/
lemma doubleExtension_old_ports_interior (home : V → Option H) (a : Shape V) (ha : a.Valid G S) {u v : V}
    (hu : G.Adj a.left u) (hv : G.Adj a.right v) (huS : u ∉ S) (hvS : v ∉ S)
    (huOther : u ≠ a.right) (hvOther : v ≠ a.left) (huv : u ≠ v)
    (huCross : home a.left ≠ home u) (hvCross : home a.right ≠ home v) :
    Disjoint a.ports (doubleExtension home a ha hu hv huS hvS huOther hvOther huv huCross hvCross).path.endpoints := by
  change Disjoint {a.left, a.right} ({u, v} : Finset V)
  simp [hu.ne.symm, hv.ne.symm, huOther, hvOther]

end StarWindowReturn

import Submission.StarWindowLocalFree
import Submission.StarWindowBridgeHistory

/-!
# Actual bridge laws supply the local assembly geometry

Only zero-weight atoms are ignored. Positive outcomes of the Bridge owner's
new actual-survivor laws have length at least two, including when the bulk
trace stays at one vertex. Full old supports and EVERY earlier physical
interior are avoided through the current bulk embedding. There is no
conditioning of an old bridge on survival and no virtual edge in the cycle.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalEdgeExpansion
open scoped BigOperators Classical
noncomputable section
namespace StarWindowLocal
open StarWindowBridge
variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {B : SimpleGraph U} [DecidableRel B.Adj]
variable {φ : B →g G} {x y : V} (R : Request B φ x y)

lemma bridge_interior_iff (p : G.Path x y) (v : V) :
    v ∈ pathInterior p ↔ v ∈ PhysicalEdgeExpansion.interior p.val := by
  simp only [pathInterior, Finset.mem_erase, List.mem_toFinset, PhysicalEdgeExpansion.interior,
    Set.mem_setOf_eq]
  tauto

/-- Supported edge provenance survives the Bridge owner's loop erasure. -/
lemma bridge_edge_origin (D : MixingData B) (p : G.Path x y)
    (hp : 0 < (R.pathLaw D).weight p) {e : Sym2 V} (he : e ∈ p.val.edges) :
    (∃ u ∈ R.leftAccess, e = s(x, φ u)) ∨
    (∃ u ∈ R.rightAccess, e = s(y, φ u)) ∨
      ∃ u v, B.Adj u v ∧ e = s(φ u, φ v) := by
  obtain ⟨w, rfl, _⟩ := (supportLaw (R.traceLaw D)).map_pos_iff (R.pathFromTrace D) p |>.mp hp
  rcases physicalPath_edges B φ w.val (StarWindowBridge.law_legal B D R.leftLaw R.rightLaw w.val w.property)
      (R.left_adj _ (R.trace_left_member D w)) (R.right_adj _ (R.trace_right_member D w)) he
    with hs | hs | ⟨j, hj, hs⟩
  · exact Or.inl ⟨_, R.trace_left_member D w, hs⟩
  · exact Or.inr (Or.inl ⟨_, R.trace_right_member D w, hs⟩)
  · exact Or.inr (Or.inr ⟨_, _, hj, hs⟩)

/-- Even if x,y happen to be adjacent in the ambient graph, their direct edge
is NOT in this bridge law: both endpoints are external to the current bulk. -/
lemma bridge_no_terminal_edge (D : MixingData B) (p : G.Path x y)
    (hp : 0 < (R.pathLaw D).weight p) : s(x, y) ∉ p.val.edges := by
  intro he
  rcases bridge_edge_origin R D p hp he with ⟨u, _, hu⟩ | ⟨u, _, hu⟩ | ⟨u, v, _, hu⟩
  · rcases Sym2.eq_iff.mp hu with h | h
    · exact R.right_external u h.2.symm
    · exact R.left_external u h.1.symm
  · rcases Sym2.eq_iff.mp hu with h | h
    · exact R.distinct h.1
    · exact R.left_external u h.1.symm
  · rcases Sym2.eq_iff.mp hu with h | h
    · exact R.left_external u h.1.symm
    · exact R.left_external v h.1.symm

lemma terminal_edge_of_length_one {a b : V} (p : G.Walk a b) (hl : p.length = 1) :
    s(a, b) ∈ p.edges := by
  cases p with
  | nil => simp at hl
  | cons hab p =>
    cases p with
    | nil => simp
    | cons hbc p => simp only [Walk.length_cons] at hl; omega

/-- The lower length needed by the single-chain cycle case is derived from
the actual bridge construction, not inserted as a new routing hypothesis. -/
theorem bridge_length_two (D : MixingData B) (p : G.Path x y)
    (hp : 0 < (R.pathLaw D).weight p) : 2 ≤ p.val.length := by
  have hz : p.val.length ≠ 0 := fun h => R.distinct (Walk.eq_of_length_eq_zero h)
  have ho : p.val.length ≠ 1 := fun h => bridge_no_terminal_edge R D p hp (terminal_edge_of_length_one p.val h)
  omega

section Closing
variable {n : ℕ} (P : PathSystem G (Fin (n + 1)))
variable (Bulk : Fin (n + 1) → Type*) [∀ i, Fintype (Bulk i)] [∀ i, DecidableEq (Bulk i)]
variable (graph : (i : Fin (n + 1)) → SimpleGraph (Bulk i)) [∀ i, DecidableRel (graph i).Adj]
variable (embed : (i : Fin (n + 1)) → graph i →g G)
variable (request : (i : Fin (n + 1)) → Request (graph i) (embed i)
  (P.path i).last (P.path (finRotate _ i)).first)
variable (mixing : (i : Fin (n + 1)) → MixingData (graph i))
variable (path : (i : Fin (n + 1)) → G.Path (P.path i).last (P.path (finRotate _ i)).first)
variable (hpositive : ∀ i, 0 < ((request i).pathLaw (mixing i)).weight (path i))

/-- The finite table may use a DIFFERENT actual survivor bulk at every slot.
Chronological taboo covers all preceding physical interiors, not just their
bulk endpoints. Every law here is the newly constructed current-graph law. -/
def ClosingBridges.ofBridgeOutcomes
    (hold : ∀ i u j, embed i u ∉ (P.path j).walk.support)
    (hearlier : ∀ i j, j < i → ∀ u, embed i u ∉ pathInterior (path j)) : ClosingBridges P where
  walk i := (path i).val
  simple i := (path i).property
  length i := bridge_length_two (request i) (mixing i) (path i) (hpositive i)
  avoids i j v hv := by
    obtain ⟨u, rfl⟩ := ((request i).pathLaw_supported (mixing i) (path i) (hpositive i)).2.2 v
      ((bridge_interior_iff (path i) v).mpr hv)
    exact hold i u j
  disjoint := ClosingBridges.pairwise_of_earlier _ (by
    intro i j hji
    apply Set.disjoint_left.mpr
    intro v hv hw
    obtain ⟨u, rfl⟩ := ((request i).pathLaw_supported (mixing i) (path i) (hpositive i)).2.2 v
      ((bridge_interior_iff (path i) v).mpr hv)
    exact hearlier i j hji u ((bridge_interior_iff (path j) _).mpr hw))
end Closing

section Free
variable {T Hlp : Type*} [Fintype T] [DecidableEq T] [Fintype Hlp] [DecidableEq Hlp]
variable {M : PhysicalPathCover.Matching T} {A : T → Hlp → Prop}
variable (s : PhysicalPathCover.State M A) (f : Sum T Hlp ↪ V)
variable {n : ℕ} (order : Fin (n + 1) ≃ s.representatives)
variable (Bulk : Fin (n + 1) → Type*) [∀ i, Fintype (Bulk i)] [∀ i, DecidableEq (Bulk i)]
variable (graph : (i : Fin (n + 1)) → SimpleGraph (Bulk i)) [∀ i, DecidableRel (graph i).Adj]
variable (embed : (i : Fin (n + 1)) → graph i →g G)
variable (request : (i : Fin (n + 1)) → Request (graph i) (embed i)
  (f (.inl (rightLabel s order i))) (f (.inl (leftLabel s order (finRotate _ i)))))
variable (mixing : (i : Fin (n + 1)) → MixingData (graph i))
variable (path : (i : Fin (n + 1)) →
  G.Path (f (.inl (rightLabel s order i))) (f (.inl (leftLabel s order (finRotate _ i)))))
variable (hpositive : ∀ i, 0 < ((request i).pathLaw (mixing i)).weight (path i))

/-- The same actual-survivor bridge API feeds FREE, without ever asking for
an ambient realization of its abstract matching tokens. -/
def FreeBridges.ofBridgeOutcomes
    (hbranch : ∀ i u x, embed i u ≠ f x)
    (hearlier : ∀ i j, j < i → ∀ u, embed i u ∉ pathInterior (path j)) :
    FreeBridges (G := G) s f order where
  walk i := (path i).val
  simple i := (path i).property
  length i := bridge_length_two (request i) (mixing i) (path i) (hpositive i)
  avoids i x hx := by
    obtain ⟨u, hu⟩ := ((request i).pathLaw_supported (mixing i) (path i) (hpositive i)).2.2 (f x)
      ((bridge_interior_iff (path i) (f x)).mpr hx)
    exact hbranch i u x hu
  disjoint := by
    intro i j hij
    have hordered (a b : Fin (n + 1)) (hba : b < a) :
        Disjoint (PhysicalEdgeExpansion.interior (path a).val) (PhysicalEdgeExpansion.interior (path b).val) := by
      apply Set.disjoint_left.mpr
      intro v hv hw
      obtain ⟨u, rfl⟩ := ((request a).pathLaw_supported (mixing a) (path a) (hpositive a)).2.2 v
        ((bridge_interior_iff (path a) v).mpr hv)
      exact hearlier a b hba u ((bridge_interior_iff (path b) _).mpr hw)
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact (hordered j i hij).symm
    · exact hordered i j hij
end Free
end StarWindowLocal

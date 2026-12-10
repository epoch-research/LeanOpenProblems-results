import Submission.StarWindowRoutingPhysical
import Submission.StarWindowHostReplacement

/-!
# Corrected active-reference outside paths and their literal HP composites

Only active-reference EDGES are excluded. Outside paths may contain other
hosts' connectors. All their reference interiors are covered by the supplied
whole-color frozen D, which may also include untouched cycles.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
set_option maxHeartbeats 0
open scoped BigOperators Classical
noncomputable section
namespace StarWindowRouting.GraphCopy
open SimpleGraph
variable {V A : Type*} {R J : SimpleGraph V} {G : SimpleGraph A}
variable (C : GraphCopy R G)

def currentHom : R \ J →g G where
  toFun := C.hom
  map_rel' := fun h => C.hom.map_rel h.1

lemma mem_subgraph (v : V) : C.hom v ∈ C.subgraph.verts := by
  exact ⟨v, Set.mem_univ _, rfl⟩

lemma image_mem_iff [DecidableEq V] [DecidableEq A] (S : Finset V) (v : V) :
    C.hom v ∈ S.image C.hom ↔ v ∈ S := by
  constructor
  · intro hv
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hv
    exact C.injective he ▸ hw
  · intro hv
    exact Finset.mem_image.mpr ⟨v,hv,rfl⟩
end StarWindowRouting.GraphCopy

namespace StarWindowClosureLaw
open SimpleGraph StarWindowRouting StarWindowInduced StarWindowLocal PhysicalEdgeExpansion
open PhysicalPathCover StarWindowBridge
variable {V A I : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
variable [Fintype I] [DecidableEq I]
variable {R J : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel J.Adj]
variable {G : SimpleGraph A} [DecidableRel G.Adj]
variable {T D : Finset V} {d g : ℝ}
variable (C : GraphCopy R G) (P : PathSystem G I)

/-- Reuse the already-corrected physical contract verbatim through GraphCopy. -/
abbrev Outside := P.Outside C.subgraph (T.image C.hom) (D.image C.hom)

variable (O : Outside (T := T) (D := D) C P)
include O

lemma endpoint_mem (t : I × Bool) : P.endpoint t.1 t.2 ∈ T.image C.hom := by
  rw [← O.terminals]
  apply Finset.mem_biUnion.mpr
  refine ⟨t.1, Finset.mem_univ _, ?_⟩
  rcases t with ⟨i,b⟩
  cases b <;> simp [PathSystem.endpoint, PositivePath.endpoints]

lemma endpoints_complete (v : A) : v ∈ T.image C.hom ↔ ∃ t : I × Bool, P.endpoint t.1 t.2 = v := by
  constructor
  · intro hv
    rw [← O.terminals] at hv
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    rcases Finset.mem_insert.mp hi with hi | hi
    · exact ⟨(i,false), hi.symm⟩
    · exact ⟨(i,true), (Finset.mem_singleton.mp hi).symm⟩
  · rintro ⟨t,rfl⟩
    exact endpoint_mem C P O t

/-- Actual reference label of a physical endpoint, not an invented token edge. -/
def endpointRef (t : I × Bool) : Vertex T :=
  ⟨Classical.choose (Finset.mem_image.mp (endpoint_mem C P O t)),
    (Classical.choose_spec (Finset.mem_image.mp (endpoint_mem C P O t))).1⟩

lemma endpointRef_spec (t : I × Bool) : C.hom (endpointRef C P O t) = P.endpoint t.1 t.2 :=
  (Classical.choose_spec (Finset.mem_image.mp (endpoint_mem C P O t))).2

/-- The mandatory path matching has exactly the actual reference terminal set. -/
def endpointEquiv : (I × Bool) ≃ Vertex T := Equiv.ofBijective (endpointRef C P O) (by
  constructor
  · intro t s hts
    apply P.endpoint_injective
    change P.endpoint t.1 t.2 = P.endpoint s.1 s.2
    rw [← endpointRef_spec C P O t, ← endpointRef_spec C P O s, hts]
  · intro v
    obtain ⟨t, ht⟩ := (endpoints_complete C P O (C.hom v)).mp
      (Finset.mem_image.mpr ⟨v, v.property, rfl⟩)
    exact ⟨t, Subtype.ext (C.injective ((endpointRef_spec C P O t).trans ht))⟩)

lemma endpointEquiv_spec (t : I × Bool) : C.hom (endpointEquiv C P O t) = P.endpoint t.1 t.2 :=
  endpointRef_spec C P O t

/-- Every unmasked nonterminal reference label avoids WHOLE old path supports. -/
theorem outside_avoids {u : V} (huT : u ∉ T) (huD : u ∉ D) (i : I) :
    C.hom u ∉ (P.path i).walk.support := by
  intro hsupport
  by_cases hend : C.hom u ∈ (P.path i).endpoints
  · have ht : C.hom u ∈ T.image C.hom := by
      rw [← O.terminals]
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hend⟩
    exact huT ((C.image_mem_iff T u).mp ht)
  · have hi : C.hom u ∈ (P.path i).interior :=
      Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hsupport,hend⟩
    have hd := O.interiors_masked i (C.hom u) hi (C.mem_subgraph u)
    exact huD ((C.image_mem_iff D u).mp hd)

variable (Q : Reservoirs R J T D d g)

def helper : Vertex Q.left ↪ A :=
  ⟨fun u => C.hom u, fun _ _ he => Subtype.ext (C.injective he)⟩
lemma helper_avoids (u : Vertex Q.left) (i : I) : helper C Q u ∉ (P.path i).walk.support :=
  outside_avoids C P O (Q.left_out u.property).1 (Q.left_out u.property).2 i

lemma spoke (t : I × Bool) (u : Vertex Q.left) (ht : Q.incidence (endpointEquiv C P O) t u) :
    G.Adj (P.endpoint t.1 t.2) (helper C Q u) := by
  rw [← endpointEquiv_spec C P O t]
  exact C.hom.map_rel ht.1

/-- Full literal old paths or their reversals, plus real current helper spokes. -/
def composites : CompositeFamily P.matching (Q.incidence (endpointEquiv C P O)) G :=
  P.compositeFamily (helper C Q) (helper_avoids C P O Q) (Q.incidence (endpointEquiv C P O))
    (spoke C P O Q)

lemma composite_branch (x : Sum (I × Bool) (Vertex Q.left)) :
    (composites C P O Q).vertex x = C.hom (Q.branch (endpointEquiv C P O) x) := by
  cases x with
  | inl t => exact (endpointEquiv_spec C P O t).symm
  | inr u => rfl

lemma composite_support (t : I × Bool) (v : A) :
    v ∈ ((composites C P O Q).composite t).support ↔ v ∈ (P.path t.1).walk.support := by
  change v ∈ ((P.oriented t).copy rfl rfl).support ↔ _
  rw [Walk.support_copy]
  exact P.oriented_support t v

lemma composite_edges (edge : Sym2 A) :
    (∃ t, edge ∈ ((composites C P O Q).composite t).edges) ↔
      ∃ i, edge ∈ (P.path i).walk.edges :=
  P.compositeFamily_edges (helper C Q) (helper_avoids C P O Q)
    (Q.incidence (endpointEquiv C P O)) (spoke C P O Q) edge

/-- U2 avoids every actual HP-chain vertex, including all mandatory interiors. -/
lemma hp_avoids_right (s : State P.matching (Q.incidence (endpointEquiv C P O)))
    (i : s.representatives) (u : Vertex Q.right) : C.hom u ∉ ((composites C P O Q).path s i).support := by
  intro hv
  rcases hp_support (composites C P O Q) s i hv with ⟨t, ht⟩ | ⟨v, hv⟩
  · exact outside_avoids C P O (Q.right_out u.property).1 (Q.right_out u.property).2 t.1
      ((composite_support C P O Q t _).mp ht)
  · rw [composite_branch] at hv
    have he : (v : V) = (u : V) := C.injective hv
    exact Q.left_right v.property (he.symm ▸ u.property)

omit O in
/-- A mapped/copied actual interior has a genuine preimage interior.
The proof does not treat endpoints or holding tokens as bulk vertices. -/
lemma interior_copy_map {H : SimpleGraph V} {x y : V} (φ : H →g G) (p : H.Path x y)
    {a b : A} (hx : φ x = a) (hy : φ y = b) {v : A}
    (hv : v ∈ PhysicalEdgeExpansion.interior ((p.val.map φ).copy hx hy)) :
    ∃ u ∈ pathInterior p, φ u = v := by
  have hs := hv.1
  rw [Walk.support_copy, Walk.support_map] at hs
  obtain ⟨u, hu, huv⟩ := List.mem_map.mp hs
  refine ⟨u, ?_, huv⟩
  simp only [pathInterior, Finset.mem_erase, List.mem_toFinset]
  refine ⟨?_, ?_, hu⟩
  · intro he
    subst u
    exact hv.2.2 (huv.symm.trans hy)
  · intro he
    subst u
    exact hv.2.1 (huv.symm.trans hx)

end StarWindowClosureLaw

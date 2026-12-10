import Submission.StarWindowRoutingPhysical

/-! # Fixed finite representations of the actual FREE path matching -/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
noncomputable section
namespace StarWindowFreeLaw
open SimpleGraph StarWindowRouting StarWindowLocal StarWindowBridge
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {R H J : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel H.Adj] [DecidableRel J.Adj]

/-- Change only the graph proof, not one physical vertex or edge. -/
def weaken (P : PathSystem H I) (hle : H ≤ R) : PathSystem R I where
  path i := {
    first := (P.path i).first
    last := (P.path i).last
    walk := (P.path i).walk.mapLe hle
    simple := (P.path i).simple.mapLe hle
    distinct := (P.path i).distinct }
  disjoint := by
    intro i j hij
    simpa only [Walk.support_mapLe_eq_support] using P.disjoint hij

def alphabet (P : PathSystem R I) (i : I) : PathAlphabet R :=
  ⟨(P.path i).first, (P.path i).last, ⟨(P.path i).walk, (P.path i).simple⟩⟩

/-- No infinite walk space is used as the outcome alphabet. -/
def finitePaths (P : PathSystem R I) : FreeOutcome R := Finset.univ.image (alphabet P)

lemma finitePaths_edges (P : PathSystem R I) (a b : V) :
    (∃ p ∈ finitePaths P, s(a,b) ∈ p.2.2.val.edges) ↔ ∃ i, s(a,b) ∈ (P.path i).walk.edges := by
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨i, he⟩
  · rintro ⟨i, hi⟩
    exact ⟨alphabet P i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩

/-- Physical path-family validity transfers to the fixed finite alphabet. -/
theorem finitePaths_valid (P : PathSystem R I) {T D : Finset V}
    (hend : ∀ v, (∃ i b, P.endpoint i b = v) ↔ v ∈ T)
    (havoid : ∀ i v, v ∈ (P.path i).walk.support → v ∉ D)
    (hunused : ∀ i a b, s(a,b) ∈ (P.path i).walk.edges → ¬J.Adj a b) :
    FreeValid (J := J) T D (finitePaths P) where
  positive := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact (P.path i).distinct
  disjoint := by
    intro p hp q hq hpq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact P.disjoint (fun hij => hpq (hij ▸ rfl))
  endpoints := by
    intro v
    constructor
    · rintro ⟨p, hp, hv | hv⟩ <;> obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      · exact (hend v).mp ⟨i, false, hv.symm⟩
      · exact (hend v).mp ⟨i, true, hv.symm⟩
    · intro hv
      obtain ⟨i, b, hi⟩ := (hend v).mpr hv
      refine ⟨alphabet P i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
      cases b
      · exact Or.inl hi.symm
      · exact Or.inr hi.symm
  avoids := by
    intro p hp v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact havoid i v hv
  unused := by
    intro p hp a b he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hunused i a b he

end StarWindowFreeLaw

namespace StarWindowRouting.FreeValid
open SimpleGraph StarWindowLocal StarWindowBridge
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {R J : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel J.Adj]
variable {T D : Finset V} {o : FreeOutcome R} (ho : FreeValid (J := J) T D o)

/-- Direct consumer adapter: actual finite-indexed positive disjoint paths. -/
def pathSystem : PathSystem R o where
  path p := ⟨p.val.1, p.val.2.1, p.val.2.2.val, p.val.2.2.property, ho.positive p.val p.property⟩
  disjoint := fun _ _ h => ho.disjoint _ (Subtype.property _) _ (Subtype.property _)
    (fun he => h (Subtype.ext he))

lemma pathSystem_endpoints (v : V) : (∃ i b, ho.pathSystem.endpoint i b = v) ↔ v ∈ T := by
  rw [← ho.endpoints v]
  constructor
  · rintro ⟨p, b, hp⟩
    refine ⟨p.val, p.property, ?_⟩
    cases b
    · exact Or.inl hp.symm
    · exact Or.inr hp.symm
  · rintro ⟨p, hp, hv | hv⟩
    · exact ⟨⟨p,hp⟩, false, hv.symm⟩
    · exact ⟨⟨p,hp⟩, true, hv.symm⟩

lemma pathSystem_edges (a b : V) : ho.pathSystem.graph.Adj a b ↔
    ∃ p ∈ o, s(a,b) ∈ p.2.2.val.edges := by
  rw [← SimpleGraph.mem_edgeSet, ho.pathSystem.graph_edges]
  constructor
  · rintro ⟨p,hp⟩; exact ⟨p.val,p.property,hp⟩
  · rintro ⟨p,hp,he⟩; exact ⟨⟨p,hp⟩,he⟩
end StarWindowRouting.FreeValid

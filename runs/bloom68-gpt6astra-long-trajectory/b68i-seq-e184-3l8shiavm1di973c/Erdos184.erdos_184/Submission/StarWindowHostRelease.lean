import Submission.StarWindowHostInitialization

/-!
# Actual release endpoints and nonempty outside material

Releasing a vertex-disjoint positive connector path system from one color's
actual cycles leaves EXACTLY its endpoint set as the degree-one boundary.
Thus the extracted positive outside paths have terminals T, not an assumed
matching or a projected walk. Untouched cycles and isolated released
connector interiors are absent from the extracted index type.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalGraph SelectiveScaffold StarWindowLocal StarWindowSweep
open scoped BigOperators Classical
noncomputable section
namespace StarWindowHost.CycleFamily
variable {V I : Type*} [Fintype V] {G : SimpleGraph V} (F : CycleFamily G)

lemma graph_degree_zero_or_two (v : V) :
    (familyGraph F.pieces).degree v = 0 ∨ (familyGraph F.pieces).degree v = 2 := by
  have he : Even ((familyGraph F.pieces).degree v) := by
    convert familyGraph_even F.cycles F.edges_disjoint v using 1 <;> congr!
  have hd : (familyGraph F.pieces).degree v ≤ 2 := by
    convert F.graph_degree_le v using 1 <;> congr!
  obtain ⟨k, hk⟩ := he
  omega

variable (C : PathSystem G I)
variable (hused : ∀ i e, e ∈ (C.path i).walk.edges → F.Used e)

include hused in
lemma connector_le_touched : C.graph ≤ familyGraph (F.touched C.graph.edgeSet) := by
  intro v w hvw
  obtain ⟨i, hi⟩ := hvw
  have he : s(v, w) ∈ (C.path i).walk.edges := (C.path i).walk.mem_edges_toSubgraph.mp hi
  obtain ⟨B, hB, heB⟩ := hused i s(v, w) he
  exact ⟨B, (F.mem_touched _ _).mpr ⟨hB, s(v, w), heB, ⟨i, hi⟩⟩, heB⟩

include hused in
lemma release_graph_union : C.graph ⊔ F.residual C.graph.edgeSet =
    familyGraph (F.touched C.graph.edgeSet) := by
  ext v w
  constructor
  · rintro (hc | hr)
    · exact F.connector_le_touched C hused hc
    · exact ((familyGraph _).deleteEdges_le _) hr
  · intro h
    by_cases hc : C.graph.Adj v w
    · exact Or.inl hc
    · exact Or.inr (deleteEdges_adj.mpr ⟨h, hc⟩)

lemma release_edges_disjoint : Disjoint C.graph.edgeSet (F.residual C.graph.edgeSet).edgeSet := by
  apply Set.disjoint_left.mpr
  intro e he hr
  obtain ⟨_, _, _, hn⟩ := (F.residual_edges C.graph.edgeSet e).mp hr
  exact hn he

include hused in
/-- Endpoint degree is computed in the actual touched-cycle remainder. -/
theorem residual_degree_one (v : V) :
    (F.residual C.graph.edgeSet).degree v = 1 ↔ C.graph.degree v = 1 := by
  have hs : (familyGraph (F.touched C.graph.edgeSet)).degree v =
      C.graph.degree v + (F.residual C.graph.edgeSet).degree v := by
    calc
      _ = (C.graph ⊔ F.residual C.graph.edgeSet).degree v := by
        simp only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
        rw [F.release_graph_union C hused]
      _ = _ := by
        convert degree_sup_of_disjoint_edges (F.release_edges_disjoint C) v using 1 <;> congr!
  have hz := (F.restrict (F.touched C.graph.edgeSet) (Finset.filter_subset _ _)).graph_degree_zero_or_two v
  change (familyGraph (F.touched C.graph.edgeSet)).degree v = 0 ∨
    (familyGraph (F.touched C.graph.edgeSet)).degree v = 2 at hz
  omega

include hused in
/-- The constructed residual path system has EXACTLY the actual released
connector endpoints, with no shadow terminal or singleton path inserted. -/
theorem extract_connector_endpoints (v : V) :
    (∃ i b, (F.extract C.graph.edgeSet).paths.endpoint i b = v) ↔
      ∃ j b, C.endpoint j b = v := by
  rw [F.extract_endpoints, F.residual_degree_one C hused, C.degree_one_iff]
end StarWindowHost.CycleFamily

namespace StarWindowSweep.OwnedColor
open StarWindowHost
variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]
variable {G : SimpleGraph V} {P : PathSystem G I} (A : OwnedColor P)
variable (released : Set (Sym2 V))

/-- A touched owned cycle cannot disappear as pure connector material:
every counted cycle owns a positive original path, none of whose edges are
released. The actual extracted outside index type is therefore nonempty. -/
theorem extract_nonempty_of_touched
    (hmaterial : ∀ i e, e ∈ (P.path i).walk.edges → e ∉ released)
    (htouched : (A.family.touched released).Nonempty) :
    Nonempty (PositiveComponent (A.family.residual released)) := by
  obtain ⟨B, hB⟩ := htouched
  obtain ⟨i, hi⟩ := A.onto B (A.family.mem_touched _ _ |>.mp hB).1
  have he := Walk.mk_start_snd_mem_edges (P.path i).not_nil
  have heB := A.retains i _ he
  rw [hi] at heB
  obtain ⟨j, _⟩ := ((A.family.extract released).exact_edges _).mpr
    ⟨B, hB, heB, hmaterial i _ he⟩
  exact ⟨j⟩
end StarWindowSweep.OwnedColor

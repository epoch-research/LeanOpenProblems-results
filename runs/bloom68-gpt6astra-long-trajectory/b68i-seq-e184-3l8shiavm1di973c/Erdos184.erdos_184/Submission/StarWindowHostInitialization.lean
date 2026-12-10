import Submission.StarWindowHostPathDegree
import Submission.StarWindowHostConnectors

/-!
# FREE initialization of a color by actual paths

Two positive, whole-vertex-disjoint path systems with the same terminal set,
intersecting only there and using disjoint actual edges, form a degree-zero-
or-two graph. Its elementary cycle partition is vertex-disjoint. Every cycle
contains mandatory material because the connector path graph is a forest.
No edge of an abstract terminal token enters this construction.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalGraph SelectiveScaffold StarWindowLocal StarWindowHost StarWindowSweep
open scoped BigOperators Classical
noncomputable section
namespace StarWindowHost
variable {V I J : Type*} [Fintype V] {G A B : SimpleGraph V}

lemma degree_sup_of_disjoint_edges (hdis : Disjoint A.edgeSet B.edgeSet) (v : V) :
    (A ⊔ B).degree v = A.degree v + B.degree v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_sup]
  have hd : Disjoint (A.neighborFinset v) (B.neighborFinset v) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    exact Set.disjoint_left.mp hdis (A.mem_edgeSet.mpr ((mem_neighborFinset _ _ _).mp hw))
      (B.mem_edgeSet.mpr ((mem_neighborFinset _ _ _).mp hw'))
  rw [Finset.card_union_of_disjoint hd, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]

/-- An even degree-at-most-two graph partitions into vertex-disjoint ACTUAL
simple cycles. Ambient chords are not included. -/
theorem exists_cycle_family (hAG : A ≤ G) (he : EvenGraph A) (hd : ∀ v, A.degree v ≤ 2) :
    ∃ F : CycleFamily G, ∀ e, F.Used e ↔ e ∈ A.edgeSet := by
  obtain ⟨D, hc, hdec⟩ := exists_elementary_cycle_partition A he
  have hverts : Set.PairwiseDisjoint (D : Set A.Subgraph) Subgraph.verts := by
    intro C hC B hB hne
    apply Set.disjoint_left.mpr
    intro v hvC hvB
    have hcC : C.spanningCoe.degree v = 2 := by
      rw [StarWindowCompletion.degree_cycle C (hc C hC), if_pos hvC]
    have hcB : B.spanningCoe.degree v = 2 := by
      rw [StarWindowCompletion.degree_cycle B (hc B hB), if_pos hvB]
    have hfour : 4 ≤ A.degree v := by
      calc
        4 = ∑ E ∈ ({C, B} : Finset A.Subgraph), E.spanningCoe.degree v := by
          rw [Finset.sum_insert (show C ∉ ({B} : Finset A.Subgraph) from by simpa only [Finset.mem_singleton] using hne),
            Finset.sum_singleton, hcC, hcB]
        _ ≤ ∑ E ∈ D, E.spanningCoe.degree v := Finset.sum_le_sum_of_subset (by
          intro E hE
          rcases Finset.mem_insert.mp hE with rfl | hE
          · exact hC
          · exact Finset.mem_singleton.mp hE ▸ hB)
        _ = A.degree v := (StarWindowCompletion.degree_partition hdec v).symm
    have := hd v
    omega
  let F : CycleFamily G := {
    pieces := liftFamily hAG D
    cycles := by
      intro C hC
      obtain ⟨C', hC', rfl⟩ := (mem_liftFamily hAG D C).mp hC
      exact hc C' hC'
    disjoint := by
      intro C hC B hB hne
      obtain ⟨C', hC', rfl⟩ := (mem_liftFamily hAG D C).mp hC
      obtain ⟨B', hB', rfl⟩ := (mem_liftFamily hAG D B).mp hB
      exact hverts hC' hB' (fun h => hne (congrArg (liftSubgraph hAG) h)) }
  refine ⟨F, ?_⟩
  intro e
  have hh := (lift_decomposition hAG hdec).2
  change (∃ C ∈ liftFamily hAG D, e ∈ C.edgeSet) ↔ _
  rw [← hh]
  simp only [Set.mem_iUnion, exists_prop]

variable (P : PathSystem G I) (C : PathSystem G J)

/-- The same terminal set, without choosing a pairing on it. -/
def SameEndpoints : Prop := ∀ v,
  (∃ i b, P.endpoint i b = v) ↔ ∃ j b, C.endpoint j b = v

/-- Temporary full-shadow avoidance makes every meeting point a terminal.
Both mandatory and connector interiors are otherwise arbitrary lengths. -/
def OnlyEndpointIntersections : Prop := ∀ i j v,
  v ∈ (P.path i).walk.support → v ∈ (C.path j).walk.support → ∃ b, P.endpoint i b = v

lemma union_degree_zero_or_two (hends : SameEndpoints P C) (hinter : OnlyEndpointIntersections P C)
    (hedges : Disjoint P.graph.edgeSet C.graph.edgeSet) (v : V) :
    (P.graph ⊔ C.graph).degree v = 0 ∨ (P.graph ⊔ C.graph).degree v = 2 := by
  rw [degree_sup_of_disjoint_edges hedges]
  by_cases hv : ∃ i b, P.endpoint i b = v
  · have hp := (P.degree_one_iff v).mpr hv
    have hc := (C.degree_one_iff v).mpr ((hends v).mp hv)
    rw [hp, hc]; exact Or.inr rfl
  · have hp1 : P.graph.degree v ≠ 1 := fun h => hv ((P.degree_one_iff v).mp h)
    have hc1 : C.graph.degree v ≠ 1 := fun h => hv ((hends v).mpr ((C.degree_one_iff v).mp h))
    have hp2 := P.degree_le_two v
    have hc2 := C.degree_le_two v
    have hn : P.graph.degree v = 0 ∨ C.graph.degree v = 0 := by
      by_contra h
      push Not at h
      obtain ⟨i, hi⟩ := (P.degree_pos_iff v).mp (Nat.pos_of_ne_zero h.1)
      obtain ⟨j, hj⟩ := (C.degree_pos_iff v).mp (Nat.pos_of_ne_zero h.2)
      obtain ⟨b, hb⟩ := hinter i j v hi hj
      exact hv ⟨i, b, hb⟩
    omega

/-- Initial physical cycle family from mandatory paths and FREE paths. -/
theorem exists_initialized_family (hends : SameEndpoints P C) (hinter : OnlyEndpointIntersections P C)
    (hedges : Disjoint P.graph.edgeSet C.graph.edgeSet) :
    ∃ F : CycleFamily G, ∀ e, F.Used e ↔ e ∈ P.graph.edgeSet ∨ e ∈ C.graph.edgeSet := by
  have hz := union_degree_zero_or_two P C hends hinter hedges
  have he : EvenGraph (P.graph ⊔ C.graph) := by
    intro v
    have hh : Even ((P.graph ⊔ C.graph).degree v) := by
      rcases hz v with h | h <;> rw [h] <;> norm_num
    convert hh using 1 <;> congr!
  have hdeg : ∀ v, (P.graph ⊔ C.graph).degree v ≤ 2 := by
    intro v; rcases hz v with h | h <;> omega
  obtain ⟨F, hF⟩ := exists_cycle_family (sup_le P.graph_le C.graph_le) he (by
    intro v
    convert hdeg v using 1 <;> congr!)
  refine ⟨F, ?_⟩
  intro e
  rw [hF e, edgeSet_sup]
  rfl

/-- An initial cycle cannot consist solely of connector material. -/
lemma initialized_has_material (F : CycleFamily G)
    (hF : ∀ e, F.Used e ↔ e ∈ P.graph.edgeSet ∨ e ∈ C.graph.edgeSet)
    {B : G.Subgraph} (hB : B ∈ F.pieces) :
    ∃ i e, e ∈ (P.path i).walk.edges ∧ e ∈ B.edgeSet := by
  by_contra h
  push Not at h
  let p := SelectiveScaffold.cycleWalk B (F.cycles B hB)
  have hc : ∀ e ∈ p.walk.edges, e ∈ C.graph.edgeSet := by
    intro e he
    have heB : e ∈ B.edgeSet := (SelectiveScaffold.cycleWalk_edges B (F.cycles B hB) e).mp he
    rcases (hF e).mp ⟨B, hB, heB⟩ with heP | heC
    · obtain ⟨i, hi⟩ := (P.graph_edges e).mp heP
      exact (h i e hi heB).elim
    · exact heC
  exact C.graph_acyclic (p.walk.transfer C.graph hc) (p.simple.transfer hc)

/-- All original mandatory paths acquire unique literal cycle owners. FREE
initialization therefore produces a genuine physical ownership state. -/
theorem exists_initialized_owned [Fintype I] [DecidableEq I]
    (hends : SameEndpoints P C) (hinter : OnlyEndpointIntersections P C)
    (hedges : Disjoint P.graph.edgeSet C.graph.edgeSet) :
    ∃ A : OwnedColor P, ∀ e, A.family.Used e ↔ e ∈ P.graph.edgeSet ∨ e ∈ C.graph.edgeSet := by
  obtain ⟨F, hF⟩ := exists_initialized_family P C hends hinter hedges
  have ho (i : I) : ∃ B ∈ F.pieces, (∀ e ∈ (P.path i).walk.edges, e ∈ B.edgeSet) ∧
      ∀ v ∈ (P.path i).walk.support, v ∈ B.verts :=
    F.positive_owner (P.path i) (fun e he => (hF e).mpr (Or.inl ((P.graph_edges e).mpr ⟨i, he⟩)))
  let owner : I → G.Subgraph := fun i => Classical.choose (ho i)
  have hmem (i : I) : owner i ∈ F.pieces := (Classical.choose_spec (ho i)).1
  have hret (i : I) : ∀ e ∈ (P.path i).walk.edges, e ∈ (owner i).edgeSet := (Classical.choose_spec (ho i)).2.1
  let A : OwnedColor P := {
    family := F
    owner := owner
    owner_mem := hmem
    retains := hret
    onto := by
      intro B hB
      obtain ⟨i, e, heP, heB⟩ := initialized_has_material P C F hF hB
      exact ⟨i, F.edge_owner (hmem i) hB (hret i e heP) heB⟩ }
  exact ⟨A, hF⟩
end StarWindowHost

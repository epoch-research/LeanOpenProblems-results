import Submission.StarWindowScheduleVisit
import Submission.StarWindowSweepPacking

/-!
# An ACTUALLY constructed geometric host-major schedule

Every cons step is selected from the complete local host experiment proved
for its actual current configuration. The final state is computed; neither
a schedule nor a final-reference disjointness verdict is an input.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSchedule
open SimpleGraph StarWindowPreprocess StarWindowLocal StarWindowHost StarWindowRouting StarWindowSweep
open StarWindowCutoff StarWindowColor StarWindowExecution StarWindowExecution.Prepared
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {Ω P : Finset V} {D : ScaleData} {gates : Gates D}
variable {C : Candidate G Ω P D gates}

/-- A coherent physical table: each local law was run after the preceding
host's successful physical replacement, and before any ambient deletion. -/
inductive GeometricSchedule : Configuration C → List C.Hosts → Type _
  | nil (A : Configuration C) : GeometricSchedule A []
  | cons {A : Configuration C} {i : C.Hosts} {hosts : List C.Hosts}
      (step : A.HostVisit i) (rest : GeometricSchedule step.execute hosts) : GeometricSchedule A (i :: hosts)

namespace GeometricSchedule

def build (hN : Ω.card = D.N) : (A : Configuration C) → (hosts : List C.Hosts) → GeometricSchedule A hosts
  | A, [] => .nil A
  | A, i :: hosts =>
      let step := Classical.choice (A.exists_hostVisit hN i)
      .cons step (build hN step.execute hosts)

/-- Computed final physical configuration, not a supplied desired state. -/
def final : {A : Configuration C} → {hosts : List C.Hosts} → GeometricSchedule A hosts → Configuration C
  | _, _, .nil A => A
  | _, _, .cons _ rest => final rest

variable {A : Configuration C} {hosts : List C.Hosts} (S : GeometricSchedule A hosts)

lemma final_relation (c : Colors C) : (S.final.color c).relation =
    sweep (endpointHosts (paths C c) (home C)) (A.color c).relation hosts := by
  induction S with
  | nil _ => rfl
  | @cons A i hosts step rest ih =>
    change (rest.final.color c).relation = sweep _ (visit _ (A.color c).relation i) hosts
    rw [ih,step.execute_relation]

/-- Retention is actual original mandatory ownership, not quotient material. -/
lemma final_retains (c : Colors C) (j : ColorIndex C c) {e : Sym2 V}
    (he : e ∈ ((paths C c).path j).walk.edges) : e ∈ ((S.final.color c).owner j).edgeSet :=
  (S.final.color c).retains j e he

lemma final_other_reference (i : C.Hosts) (hi : i ∉ hosts) (c : Colors C)
    {e : Sym2 V} (he : e ∈ (copy C i).subgraph.edgeSet) :
    (S.final.color c).family.Used e ↔ (A.color c).family.Used e := by
  induction S with
  | nil _ => rfl
  | @cons A k hosts step rest ih =>
    have hik : i ≠ k := fun h => hi (h ▸ List.mem_cons_self)
    have hit : i ∉ hosts := fun h => hi (List.mem_cons_of_mem _ h)
    exact (ih hit).trans (step.execute_other_reference hik c he)

/-- Disjointness is FINALIZED at the actual visit and preserved through all
later different references, even when their outside paths contain its edges. -/
lemma final_reference_disjoint (i : C.Hosts) (hi : i ∈ hosts)
    {c d : Colors C} (hcd : c ≠ d) {e : Sym2 V} (he : e ∈ (copy C i).subgraph.edgeSet)
    (hc : (S.final.color c).family.Used e) (hd : (S.final.color d).family.Used e) : False := by
  induction S with
  | nil _ => simp at hi
  | @cons A k hosts step rest ih =>
    by_cases hit : i ∈ hosts
    · exact ih hit hc hd
    · have hik : i = k := (List.mem_cons.mp hi).resolve_right hit
      subst k
      exact step.execute_here_disjoint hcd he
        ((rest.final_other_reference i hit c he).mp hc)
        ((rest.final_other_reference i hit d he).mp hd)

lemma final_cycle_count (c : Colors C)
    (hstart : (A.color c).relation ≤ endpointSetoid (endpointHosts (paths C c) (home C)))
    (hall : ∀ i : C.Hosts, i ∈ hosts) :
    (S.final.color c).family.pieces.card = (retainedComponents (endpointHosts (paths C c) (home C))).card := by
  have hr := S.final_relation c
  rw [sweep_eq_endpointSetoid _ _ hosts hstart hall] at hr
  apply physical_cycle_count _ (S.final.color c).family (S.final.color c).ownerIndex
    (S.final.color c).ownerIndex_onto
  intro a b
  rw [Subtype.ext_iff]
  change (S.final.color c).relation.r a b ↔ _
  rw [hr]

lemma final_count_le_hosts (c : Colors C)
    (hstart : (A.color c).relation ≤ endpointSetoid (endpointHosts (paths C c) (home C)))
    (hall : ∀ i : C.Hosts, i ∈ hosts) : (S.final.color c).family.pieces.card ≤ Fintype.card C.Hosts := by
  rw [S.final_cycle_count c hstart hall,← quotient_card]
  exact quotient_card_le_hosts _

lemma final_private_count (i : C.Hosts) (c : Fin (16 * m C i))
    (hstart : (A.color (.inl ⟨i,c⟩)).relation ≤ endpointSetoid (endpointHosts (paths C (.inl ⟨i,c⟩)) (home C)))
    (hall : ∀ i : C.Hosts, i ∈ hosts) : (S.final.color (.inl ⟨i,c⟩)).family.pieces.card ≤ 1 := by
  rw [S.final_cycle_count _ hstart hall,← quotient_card]
  apply private_quotient_card_le_one _ i
  intro j b
  have hp := private_end_hosts C j.val i c j.property.2
  cases b
  · exact hp.1
  · exact hp.2
end GeometricSchedule

/-- Fixed finite enumeration of original endpoint hosts. -/
def allHosts (C : Candidate G Ω P D gates) : List C.Hosts := (Finset.univ : Finset C.Hosts).toList
lemma mem_allHosts (C : Candidate G Ω P D gates) (i : C.Hosts) : i ∈ allHosts C := by simp [allHosts]

lemma mandatory_colors_disjoint (C : Candidate G Ω P D gates) :
    Pairwise fun c d : Colors C => Disjoint (paths C c).graph.edgeSet (paths C d).graph.edgeSet := by
  intro c d hcd
  apply Set.disjoint_left.mpr
  intro e hc hd
  obtain ⟨j,hj⟩ := ((paths C c).graph_edges e).mp hc
  obtain ⟨k,hk⟩ := ((paths C d).graph_edges e).mp hd
  have hjk : j.val ≠ k.val := fun he => hcd (j.property.2.symm.trans ((congrArg C.color he).trans k.property.2))
  exact Finset.disjoint_left.mp (C.paths_edge_disjoint hjk) (List.mem_toFinset.mpr hj) (List.mem_toFinset.mpr hk)

/-- Exact final color disjointness is discharged, allowing earlier tentative
cross-color collisions. Mandatory spokes avoid ALL original references. -/
theorem final_colors_disjoint {A : Configuration C} {hosts : List C.Hosts}
    (S : GeometricSchedule A hosts) (hall : ∀ i : C.Hosts, i ∈ hosts)
    {c d : Colors C} (hcd : c ≠ d) {e : Sym2 V}
    (hc : (S.final.color c).family.Used e) (hd : (S.final.color d).family.Used e) : False := by
  apply StarWindowSweep.final_colors_disjoint (fun c => (S.final.color c).family)
    (fun c => (paths C c).graph.edgeSet) (fun i => (copy C i).subgraph.edgeSet)
    (fun i c => (S.final.old i c).graph.edgeSet) S.final.exact_edges
    (mandatory_colors_disjoint C) ?_ ?_ S.final.connectors.inside ?_ hcd hc hd
  · intro c i
    apply Set.disjoint_left.mpr
    intro e hm hr
    obtain ⟨j,hj⟩ := ((paths C c).graph_edges e).mp hm
    exact mandatory_avoids C i c j e hj hr
  · intro i k hik
    apply Set.disjoint_left.mpr
    intro e hi hk
    induction e using Sym2.ind with | _ v w =>
      exact Set.disjoint_left.mp (copies_disjoint C hik)
        ((copy C i).subgraph.edge_vert hi) ((copy C k).subgraph.edge_vert hk)
  · intro i c d hcd
    apply Set.disjoint_left.mpr
    intro e hc hd
    have he := S.final.connectors.inside i c hc
    exact S.final_reference_disjoint i (hall i) hcd he
      ((S.final.used_in_reference i c he).mpr hc) ((S.final.used_in_reference i d he).mpr hd)
end StarWindowSchedule

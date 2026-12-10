import Submission.StarWindowSchedulePatch

/-!
# A computed physical host visit

The visit stores the actual complete-history outcome selected by M6, then
computes all next color states and connector tables. It has no supplied next
state, merger conclusion, or cross-color final-packing field.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowExecution.Prepared
open SimpleGraph StarWindowPreprocess StarWindowLocal StarWindowHost StarWindowRouting StarWindowSweep
open StarWindowCutoff StarWindowColor
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {Ω P : Finset V} {D : ScaleData} {gates : Gates D}
variable {C : Candidate G Ω P D gates}

lemma ConnectorTable.edges_other (B : ConnectorTable C) {i k : C.Hosts} (hik : i ≠ k) (c d : Colors C) :
    Disjoint (B.table i c).graph.edgeSet (B.table k d).graph.edgeSet := by
  apply Set.disjoint_left.mpr
  intro e hi hk
  induction e using Sym2.ind with | _ v w =>
    exact Set.disjoint_left.mp (copies_disjoint C hik)
      ((copy C i).subgraph.edge_vert (B.inside i c hi))
      ((copy C k).subgraph.edge_vert (B.inside k d hk))

namespace Configuration
variable (A : Configuration C)

lemma used_in_reference (i : C.Hosts) (c : Colors C) {e : Sym2 V} (he : e ∈ (copy C i).subgraph.edgeSet) :
    (A.color c).family.Used e ↔ e ∈ (A.old i c).graph.edgeSet := by
  constructor
  · rintro ⟨B,hB,hBE⟩
    exact A.old_exhausts i c B hB e hBE he
  · intro hc
    exact (A.exact_edges c e).mpr (Or.inr ⟨i,hc⟩)

/-- Output of the complete unconditioned host experiment. Its fields are
proved by `exists_host_outcomes`, not asserted as an execution assumption. -/
structure HostVisit (i : C.Hosts) where
  outcome : Colors C → ClosureOutcome G (C.Ref i)
  valid : ∀ c, ClosureValid (J := (⊥ : SimpleGraph (C.Ref i))) (copy C i)
    (A.outsidePaths i c) (visitShadows C i c) (outcome c)
  disjoint : Pairwise fun c d => Disjoint (outcome c).2.edgeSet (outcome d).2.edgeSet

/-- The actual complete visit exists for EVERY actual current configuration. -/
theorem exists_hostVisit (hN : Ω.card = D.N) (i : C.Hosts) : Nonempty (A.HostVisit i) := by
  obtain ⟨o,hv,hd,_⟩ := A.exists_host_outcomes hN i
  exact ⟨⟨o,hv,hd⟩⟩

namespace HostVisit
variable {A} {i : C.Hosts} (H : A.HostVisit i)

def patch (c : Colors C) : A.ColorPatch i c (H.outcome c) :=
  Classical.choice (A.exists_colorPatch i c (H.outcome c) (H.valid c))

def table (k : C.Hosts) (c : Colors C) : PhysicalPaths G :=
  if k = i then (H.patch c).connector else A.old k c

lemma table_here (c : Colors C) : H.table i c = (H.patch c).connector := if_pos rfl
lemma table_other {k : C.Hosts} (hki : k ≠ i) (c : Colors C) : H.table k c = A.old k c := if_neg hki

def connectors : ConnectorTable C where
  table := H.table
  endpoints := by
    intro k c
    by_cases hki : k = i
    · subst k
      simpa [table] using (H.patch c).terminals
    · simpa only [table,if_neg hki] using A.connectors.endpoints k c
  inside := by
    intro k c
    by_cases hki : k = i
    · subst k
      simpa [table] using (H.patch c).inside
    · simpa only [table,if_neg hki] using A.connectors.inside k c
  avoids := by
    intro k c
    by_cases hki : k = i
    · subst k
      rw [H.table_here c]
      exact (H.patch c).avoids
    · rw [H.table_other hki c]
      exact A.connectors.avoids k c

/-- Actual computed next configuration. Every untouched cycle is retained
by `replaceOwned`; only the active reference's old connectors are released. -/
def execute : Configuration C where
  connectors := H.connectors
  color c := (H.patch c).owned
  exact_edges := by
    intro c e
    rw [(H.patch c).ledger]
    constructor
    · rintro (⟨hold,hn⟩ | hnew)
      · rcases (A.exact_edges c e).mp hold with hm | ⟨k,hk⟩
        · exact Or.inl hm
        · have hki : k ≠ i := fun he => hn (he ▸ hk)
          exact Or.inr ⟨k,by simpa only [connectors,table,if_neg hki] using hk⟩
      · exact Or.inr ⟨i,by simpa [connectors,table] using hnew⟩
    · rintro (hm | ⟨k,hk⟩)
      · obtain ⟨j,hj⟩ := ((paths C c).graph_edges e).mp hm
        exact Or.inl ⟨(A.exact_edges c e).mpr (Or.inl hm),A.original_not_released i c j e hj⟩
      · by_cases hki : k = i
        · subst k
          exact Or.inr (by simpa [connectors,table] using hk)
        · have hk' : e ∈ (A.old k c).graph.edgeSet := by simpa only [connectors,table,if_neg hki] using hk
          exact Or.inl ⟨(A.exact_edges c e).mpr (Or.inr ⟨k,hk'⟩),
            fun hi => Set.disjoint_left.mp (A.connectors.edges_other hki c c) hk' hi⟩

lemma execute_relation (c : Colors C) : (H.execute.color c).relation =
    visit (endpointHosts (paths C c) (home C)) (A.color c).relation i := (H.patch c).relation

lemma execute_connectors_here (c : Colors C) : H.execute.old i c = (H.patch c).connector := by
  simp [Configuration.old,execute,connectors,table]

lemma execute_connectors_other {k : C.Hosts} (hki : k ≠ i) (c : Colors C) : H.execute.old k c = A.old k c := by
  simp only [Configuration.old,execute,connectors,table,if_neg hki]

/-- Every later disjoint-reference visit preserves finalized physical edges. -/
lemma execute_other_reference {k : C.Hosts} (hki : k ≠ i) (c : Colors C)
    {e : Sym2 V} (he : e ∈ (copy C k).subgraph.edgeSet) :
    (H.execute.color c).family.Used e ↔ (A.color c).family.Used e := by
  rw [H.execute.used_in_reference k c he,A.used_in_reference k c he,H.execute_connectors_other hki c]

/-- Map-level disjointness is proved with injectivity, not assumed because
coordinates happen to have distinct names. -/
lemma image_disjoint {c d : Colors C} (hcd : c ≠ d) :
    Disjoint ((copy C i).edgeImage (H.outcome c).2) ((copy C i).edgeImage (H.outcome d).2) := by
  apply Set.disjoint_left.mpr
  rintro e ⟨a,b,hab,he⟩ ⟨x,y,hxy,he'⟩
  have hmap : Sym2.map (copy C i).hom s(a,b) = Sym2.map (copy C i).hom s(x,y) := he.symm.trans he'
  have heq := Sym2.map.injective (copy C i).injective hmap
  have hc : s(a,b) ∈ (H.outcome c).2.edgeSet := hab
  have hd : s(x,y) ∈ (H.outcome d).2.edgeSet := hxy
  exact Set.disjoint_left.mp (H.disjoint hcd) hc (heq.symm ▸ hd)

/-- Genuine per-reference cross-color disjointness at the end of THIS visit. -/
theorem execute_here_disjoint {c d : Colors C} (hcd : c ≠ d)
    {e : Sym2 V} (he : e ∈ (copy C i).subgraph.edgeSet)
    (hc : (H.execute.color c).family.Used e) (hd : (H.execute.color d).family.Used e) : False := by
  rw [H.execute.used_in_reference i c he,H.execute_connectors_here c,(H.patch c).edges e] at hc
  rw [H.execute.used_in_reference i d he,H.execute_connectors_here d,(H.patch d).edges e] at hd
  exact Set.disjoint_left.mp (H.image_disjoint hcd) hc hd
end HostVisit
end Configuration
end StarWindowExecution.Prepared

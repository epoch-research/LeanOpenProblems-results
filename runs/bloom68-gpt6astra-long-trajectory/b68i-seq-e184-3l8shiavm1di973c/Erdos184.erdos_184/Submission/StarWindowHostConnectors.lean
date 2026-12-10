import Submission.StarWindowSweepPhysical
import Submission.StarWindowLocalFree

/-!
# Connector-based touched incidence, derived from actual paths

This adapter discharges `OwnedColor.ConnectorIncidence` using actual connector
paths and their exact endpoint list.  An occurrence at an interior shadow is
not an endpoint and cannot touch a cycle by itself.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalGraph SelectiveScaffold StarWindowLocal StarWindowHost
open scoped BigOperators Classical
noncomputable section
namespace StarWindowHost.CycleFamily
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (F : CycleFamily G)

/-- A walk whose edges are owned cannot change cycles at a common vertex:
within one color the actual cycle vertex supports are disjoint. -/
lemma walk_stays {x y : V} (p : G.Walk x y) {C : G.Subgraph}
    (hC : C ∈ F.pieces) (hx : x ∈ C.verts)
    (hused : ∀ e ∈ p.edges, F.Used e) : ∀ e ∈ p.edges, e ∈ C.edgeSet := by
  induction p with
  | nil => simp
  | @cons x z y hxz p ih =>
    obtain ⟨B, hB, heB⟩ := hused s(x, z) (by simp)
    have hBC : B = C := F.vertex_owner hB hC (B.edge_vert heB) hx
    subst B
    have hp := ih (C.edge_vert (C.adj_symm heB)) (fun e he => hused e (by simp [he]))
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact heB
    · exact hp e he

/-- An actual positive path belongs to one whole physical cycle, in full. -/
lemma positive_owner (p : PositivePath G) (hused : ∀ e ∈ p.walk.edges, F.Used e) :
    ∃ C ∈ F.pieces, (∀ e ∈ p.walk.edges, e ∈ C.edgeSet) ∧
      ∀ v ∈ p.walk.support, v ∈ C.verts := by
  obtain ⟨C, hC, heC⟩ := hused _ (Walk.mk_start_snd_mem_edges p.not_nil)
  have hs := F.walk_stays p.walk hC (C.edge_vert heC) hused
  refine ⟨C, hC, hs, ?_⟩
  intro v hv
  obtain ⟨e, he, hve⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil p.not_nil).mp hv
  exact Subgraph.mem_verts_of_mem_edge (hs e he) hve
end StarWindowHost.CycleFamily

namespace StarWindowSweep.OwnedColor
variable {V I J H : Type*} [Fintype V] [Fintype I] [DecidableEq I]
variable [Fintype H] [DecidableEq H]
variable {G : SimpleGraph V} {P : PathSystem G I} (A : OwnedColor P)

lemma support_owner (i : I) {v : V} (hv : v ∈ (P.path i).walk.support) : v ∈ (A.owner i).verts := by
  obtain ⟨e, he, hve⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil (P.path i).not_nil).mp hv
  exact Subgraph.mem_verts_of_mem_edge (A.retains i e he) hve

/-- Connector endpoints are exactly the ORIGINAL endpoints in the active
host. Connector interiors, including shadows, are not used in this test. -/
theorem connectorIncidence_of_paths (ends : I → Bool → H) (host : H)
    (C : PathSystem G J)
    (hused : ∀ j e, e ∈ (C.path j).walk.edges → A.family.Used e)
    (hend : ∀ v, (∃ j b, C.endpoint j b = v) ↔
      ∃ i b, P.endpoint i b = v ∧ ends i b = host) :
    A.ConnectorIncidence (released := {e | ∃ j, e ∈ (C.path j).walk.edges}) ends host := by
  intro B hB
  constructor
  · rintro ⟨e, heB, j, hej⟩
    obtain ⟨B', hB', hedges, hverts⟩ := A.family.positive_owner (C.path j) (hused j)
    have heq : B' = B := A.family.edge_owner hB' hB (hedges e hej) heB
    subst B'
    obtain ⟨i, b, hi, hh⟩ := (hend (C.path j).first).mp ⟨j, false, rfl⟩
    have hv : P.endpoint i b ∈ B.verts := by
      rw [hi]
      exact hverts _ (C.path j).walk.start_mem_support
    exact ⟨i, b, A.family.vertex_owner (A.owner_mem i) hB (A.support_owner i (P.endpoint_mem i b)) hv, hh⟩
  · rintro ⟨i, b, hi, hh⟩
    obtain ⟨j, c, hj⟩ := (hend (P.endpoint i b)).mpr ⟨i, b, rfl, hh⟩
    obtain ⟨B', hB', hedges, hverts⟩ := A.family.positive_owner (C.path j) (hused j)
    have hvB' : P.endpoint i b ∈ B'.verts := by
      rw [← hj]
      exact hverts _ (C.endpoint_mem j c)
    have hvB : P.endpoint i b ∈ B.verts := hi ▸ A.support_owner i (P.endpoint_mem i b)
    have heq := A.family.vertex_owner hB' hB hvB' hvB
    subst B'
    let e := s((C.path j).first, (C.path j).walk.snd)
    have he : e ∈ (C.path j).walk.edges := Walk.mk_start_snd_mem_edges (C.path j).not_nil
    exact ⟨e, hedges e he, j, he⟩
end StarWindowSweep.OwnedColor

namespace StarWindowLocal
variable {V T U : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]
variable {G : SimpleGraph V} {M : PhysicalPathCover.Matching T} {A : T → U → Prop}
variable (s : PhysicalPathCover.State M A) (f : Sum T U ↪ V) {n : ℕ}
variable (order : Fin (n + 1) ≃ s.representatives)
variable (spoke : ∀ t u, A t u → G.Adj (f (.inl t)) (f (.inr u)))
variable (B : FreeBridges (G := G) s f order)

/-- The exact FREE endpoint equivalence used in host initialization. -/
theorem free_endpoints_iff (v : V) :
    (∃ i b, (freeSystem s f order spoke B).endpoint i b = v) ↔
      ∃ t : T, f (.inl t) = v := by
  constructor
  · rintro ⟨i, b, hv⟩
    obtain ⟨t, ht⟩ := free_endpoint_terminal s f order spoke B i b
    exact ⟨t, ht.symm.trans hv⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨i, hi | hi⟩ := free_terminal_endpoints s f order spoke B t
    · exact ⟨i, false, hi.symm⟩
    · exact ⟨i, true, hi.symm⟩

include order in
/-- FREE has exactly half as many positive physical paths as terminals.
Unused helpers and token edges do not appear in the count. -/
theorem free_path_count : Fintype.card (s.used ⊕ Fin (n + 1)) = Fintype.card T / 2 := by
  have hc := Fintype.card_congr order
  have hh := s.helper_count
  simp only [Fintype.card_fin, Fintype.card_coe] at hc
  simpa only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hc] using hh

/-- The empty-terminal case uses no path, no connector, and no cycle. -/
def emptyFree : PathSystem G PEmpty where
  path := PEmpty.elim
  disjoint := fun i => PEmpty.elim i

@[simp] theorem emptyFree_no_edges (e : Sym2 V) :
    ¬∃ i, e ∈ ((emptyFree (G := G)).path i).walk.edges := by
  rintro ⟨i, _⟩; exact PEmpty.elim i
end StarWindowLocal

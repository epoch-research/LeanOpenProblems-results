import Submission.StarWindowLocalCycle
import Submission.StarWindowPhysicalHP

/-!
# HP-to-cycle adapter with original physical edge ownership

The HP law already has a simultaneous supported count certificate.  This
module is deterministic: it turns any of its actual states, together with
actual closing bridges, into the literal physical cycle.  It neither selects
a favorable HP count nor asserts a law after conditioning on success.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalEdgeExpansion PhysicalPathCover
open scoped BigOperators Classical
noncomputable section
namespace StarWindowLocal
variable {V I J : Type*} {G : SimpleGraph V}

namespace PathSystem
variable (P : PathSystem G I)
def reindex (e : J → I) (he : Function.Injective e) : PathSystem G J where
  path j := P.path (e j)
  disjoint := fun _ _ hij => P.disjoint (fun h => hij (he h))

lemma reindex_edges (e : J ≃ I) (edge : Sym2 V) :
    (∃ j, edge ∈ ((P.reindex e e.injective).path j).walk.edges) ↔
      ∃ i, edge ∈ (P.path i).walk.edges := by
  constructor
  · rintro ⟨j, hj⟩; exact ⟨e j, hj⟩
  · rintro ⟨i, hi⟩
    refine ⟨e.symm i, ?_⟩
    change edge ∈ (P.path (e (e.symm i))).walk.edges
    rw [e.apply_symm_apply]
    exact hi

/-- The local outside interface avoids only the active reference's EDGES.
Interior shadows may occupy reference vertices, but must lie in the frozen D. -/
structure Outside [DecidableEq V] [Fintype I] (R : G.Subgraph) (T D : Finset V) : Prop where
  terminals : (Finset.univ.biUnion fun i => (P.path i).endpoints) = T
  terminal_reference : (T : Set V) ⊆ R.verts
  terminal_shadow_disjoint : Disjoint T D
  edges_avoid : ∀ i e, e ∈ (P.path i).walk.edges → e ∉ R.edgeSet
  interiors_masked : ∀ i v, v ∈ (P.path i).interior → v ∈ R.verts → v ∈ D
end PathSystem

namespace ClosingBridges
variable {n : ℕ} {P : PathSystem G (Fin (n + 1))}

/-- Reservoir geometry discharges the full old-path taboo, not merely a taboo
on endpoints of earlier paths. All new interiors lie in the actual U2. -/
def ofBulk (U₂ : Set V)
    (q : (i : Fin (n + 1)) → G.Walk (P.path i).last (P.path (finRotate _ i)).first)
    (hs : ∀ i, (q i).IsPath) (hl : ∀ i, 2 ≤ (q i).length)
    (hbulk : ∀ i, PhysicalEdgeExpansion.interior (q i) ⊆ U₂)
    (hold : ∀ i v, v ∈ (P.path i).walk.support → v ∉ U₂)
    (hd : Pairwise fun i j => Disjoint (PhysicalEdgeExpansion.interior (q i))
      (PhysicalEdgeExpansion.interior (q j))) : ClosingBridges P where
  walk := q
  simple := hs
  length := hl
  avoids i j v hv hp := hold j v hp (hbulk i hv)
  disjoint := hd

/-- Whole chronological taboo implies mutual disjointness. -/
lemma pairwise_of_earlier (q : (i : Fin (n + 1)) →
    G.Walk (P.path i).last (P.path (finRotate _ i)).first)
    (h : ∀ i j, j < i → Disjoint (PhysicalEdgeExpansion.interior (q i))
      (PhysicalEdgeExpansion.interior (q j))) :
    Pairwise fun i j => Disjoint (PhysicalEdgeExpansion.interior (q i))
      (PhysicalEdgeExpansion.interior (q j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact (h j i hij).symm
  · exact h i j hij
end ClosingBridges

section HP
variable {T U : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]
variable {M : Matching T} {A : T → U → Prop}
variable (D : CompositeFamily M A G) (s : State M A)

/-- Nonempty mandatory material has a nonempty set of actual open chains. -/
lemma hp_representatives_nonempty [Nonempty T] : s.representatives.Nonempty := by
  obtain ⟨t⟩ := ‹Nonempty T›
  exact ⟨s.path t, s.path_mem_representatives_all t⟩

/-- A finite enumeration of the actual chains; it does not relabel vertices. -/
theorem hp_exists_order [Nonempty T] : ∃ n : ℕ, Nonempty (Fin (n + 1) ≃ s.representatives) := by
  have hp : 0 < Fintype.card s.representatives := by
    simpa using Finset.card_pos.mpr (hp_representatives_nonempty s)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hp)
  exact ⟨n, ⟨(finCongr hn.symm).trans (Fintype.equivFin s.representatives).symm⟩⟩

/-- An HP path contains no new physical vertex beyond mandatory supports and
actual terminal/helper branch labels. -/
lemma hp_support (i : s.representatives) {v : V} (hv : v ∈ (D.path s i).support) :
    (∃ t, v ∈ (D.composite t).support) ∨ ∃ u : U, D.vertex (.inr u) = v := by
  obtain ⟨e, he, hv⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil (D.path_not_nil s i)).mp hv
  have hsel := (D.mem_some_path_edges_iff s e).mp ⟨i, he⟩
  rcases hsel with ⟨t, ht⟩ | ⟨t, u, _, rfl⟩
  · exact Or.inl ⟨t, (D.composite t).mem_support_of_mem_edges ht hv⟩
  · rcases Sym2.mem_iff.mp hv with he | he
    · exact Or.inl ⟨t, by rw [he]; exact (D.composite t).start_mem_support⟩
    · exact Or.inr ⟨u, he.symm⟩

/-- Mandatory interiors in D, terminals outside U2 and helpers in U1 give the
required avoidance of the entire physical HP chains. -/
lemma hp_avoids_bulk (U₂ : Set V)
    (hmandatory : ∀ t v, v ∈ (D.composite t).support → v ∉ U₂)
    (hhelper : ∀ u, D.vertex (.inr u) ∉ U₂) (i : s.representatives) {v : V}
    (hv : v ∈ (D.path s i).support) : v ∉ U₂ := by
  rcases hp_support D s i hv with ⟨t, ht⟩ | ⟨u, rfl⟩
  · exact hmandatory t v ht
  · exact hhelper u

variable {n : ℕ} (order : Fin (n + 1) ≃ s.representatives)
variable (B : ClosingBridges ((PathSystem.ofHP D s).reindex order order.injective))

/-- All mandatory edges, selected HP spokes, and closing edges, exactly once.
This theorem is conditional only on the displayed ACTUAL geometric bridges. -/
theorem hp_cycle_edges (edge : Sym2 V) : edge ∈ B.cycleWalk.edges ↔
    (∃ t, edge ∈ (D.composite t).edges) ∨
    (∃ t u, t ∈ s.val u ∧ edge = s(D.vertex (.inl t), D.vertex (.inr u))) ∨
    ∃ i, edge ∈ (B.walk i).edges := by
  rw [B.cycleWalk_edges, (PathSystem.ofHP D s).reindex_edges order]
  change (∃ i, edge ∈ (D.path s i).edges) ∨ _ ↔ _
  rw [D.mem_some_path_edges_iff]
  exact or_assoc

/-- Original composites are retained in their entirety, not replaced by walks
with merely the same endpoint projection. -/
theorem hp_cycle_retains (t : T) : (D.composite t).edges ⊆ B.cycleWalk.edges := by
  intro e he
  exact (hp_cycle_edges D s order B e).mpr (Or.inl ⟨t, he⟩)

theorem hp_cycle_retains_support (t : T) : (D.composite t).support ⊆ B.cycleWalk.support := by
  intro v hv
  obtain ⟨e, he, hv⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil (D.composite_not_nil t)).mp hv
  exact B.cycleWalk.mem_support_of_mem_edges (hp_cycle_retains D s order B t he) hv

/-- A new edge has exactly one traversal in the same simple cycle. -/
theorem hp_cycle_exact_count [DecidableEq V] {edge : Sym2 V}
    (he : (∃ t, edge ∈ (D.composite t).edges) ∨
      (∃ t u, t ∈ s.val u ∧ edge = s(D.vertex (.inl t), D.vertex (.inr u))) ∨
      ∃ i, edge ∈ (B.walk i).edges) : B.cycleWalk.edges.count edge = 1 :=
  B.cycleWalk_edge_count ((hp_cycle_edges D s order B edge).mpr he)
end HP
end StarWindowLocal

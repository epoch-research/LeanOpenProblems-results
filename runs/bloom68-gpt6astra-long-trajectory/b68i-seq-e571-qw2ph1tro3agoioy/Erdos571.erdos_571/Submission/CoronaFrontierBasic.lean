import Submission.TreeCutResidual
import Submission.TreeCutOrientation

/-!
# Finite one-sided tree coronas: basic geometry

The only input is a finite bipartite Mathlib tree on `A ⊕ B`.
Private roots are literal new vertices, one per `A` vertex.  No embedding,
source, counting, or extremal hypothesis is part of the core data.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

namespace Erdos571.CoronaFrontier
open SimpleGraph Finset StationaryTree

variable {A B R U : Type*}

/-- Add distinct labelled leaf vertices to an arbitrary core. -/
def withLeaves (C : SimpleGraph U) (p : R → U) : SimpleGraph (R ⊕ U) where
  Adj
    | .inl _, .inl _ => False
    | .inl r, .inr u => u = p r
    | .inr u, .inl r => u = p r
    | .inr u, .inr v => C.Adj u v
  symm.symm := by
    rintro (r | u) (s | v) h <;> first | exact h | exact h.symm
  loopless.irrefl := by
    rintro (r | u) h
    · exact h
    · exact C.irrefl h

@[simp] theorem withLeaves_root_adj (C : SimpleGraph U) (p : R → U) (r : R) (u : U) :
    (withLeaves C p).Adj (.inl r) (.inr u) ↔ u = p r := Iff.rfl

@[simp] theorem withLeaves_core_adj (C : SimpleGraph U) (p : R → U) (u v : U) :
    (withLeaves C p).Adj (.inr u) (.inr v) ↔ C.Adj u v := Iff.rfl

theorem withLeaves_leaf (C : SimpleGraph U) (p : R → U) (r : R) :
    Leaf (withLeaves C p) (.inl r) (.inr (p r)) := by
  rintro (s | u) <;> simp [withLeaves]

def withLeavesCoreCopy (C : SimpleGraph U) (p : R → U) : Copy C (withLeaves C p) :=
  ⟨⟨Sum.inr, fun {_ _} h => h⟩, Sum.inr_injective⟩

theorem withLeaves_connected {C : SimpleGraph U} (hC : C.Connected) (p : R → U) :
    (withLeaves C p).Connected := by
  let : Nonempty (R ⊕ U) := hC.nonempty.map Sum.inr
  have hr (x : R ⊕ U) : ∃ u, (withLeaves C p).Reachable x (.inr u) := by
    cases x with
    | inl r => exact ⟨p r, (withLeaves_leaf C p r).adj.reachable⟩
    | inr u => exact ⟨u, Reachable.refl _⟩
  refine ⟨?_⟩
  intro x y
  obtain ⟨u, hu⟩ := hr x
  obtain ⟨v, hv⟩ := hr y
  exact hu.trans (((hC u v).map (withLeavesCoreCopy C p).toHom).trans hv.symm)

theorem withLeaves_sum_degrees [Fintype R] [Fintype U]
    (C : SimpleGraph U) (p : R → U) :
    (∑ v, (withLeaves C p).degree v) = (∑ u, C.degree u) + 2 * Fintype.card R := by
  rw [Fintype.sum_sum_type]
  have hl (r : R) : (withLeaves C p).degree (.inl r) = 1 := (withLeaves_leaf C p r).degree
  have hc (u : U) : (withLeaves C p).degree (.inr u) =
      (∑ r : R, if u = p r then 1 else 0) + C.degree u := by
    rw [degree_eq_sum, Fintype.sum_sum_type, degree_eq_sum]
    rfl
  simp_rw [hl, hc]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]
  omega

theorem withLeaves_isTree [Fintype R] [Fintype U]
    {C : SimpleGraph U} (hC : C.IsTree) (p : R → U) : (withLeaves C p).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨withLeaves_connected hC.connected p, ?_⟩
  have hd := withLeaves_sum_degrees C p
  rw [(withLeaves C p).sum_degrees_eq_twice_card_edges,
    C.sum_degrees_eq_twice_card_edges] at hd
  have hc := hC.card_edgeFinset
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    Fintype.card_sum]
  omega

/-- Bipartite core tree, with the two parts literally recorded. -/
structure Core (A B : Type*) where
  graph : SimpleGraph (A ⊕ B)
  tree : graph.IsTree
  noAA : ∀ a a', ¬ graph.Adj (.inl a) (.inl a')
  noBB : ∀ b b', ¬ graph.Adj (.inr b) (.inr b')

namespace Core
variable (C : Core A B)

abbrev Vertex (_C : Core A B) := A ⊕ B
abbrev TargetVertex (_C : Core A B) := A ⊕ (A ⊕ B)

/-- All private roots, and no dummy vertices. -/
def target : SimpleGraph C.TargetVertex := withLeaves C.graph Sum.inl

theorem target_tree [Fintype A] [Fintype B] : C.target.IsTree :=
  withLeaves_isTree C.tree Sum.inl

theorem target_root_leaf (a : A) : Leaf C.target (.inl a) (.inr (.inl a)) :=
  withLeaves_leaf C.graph Sum.inl a

theorem target_rootsIndependent : RootedGraph.RootsIndependent C.target := fun _ _ => not_false

/-- Nominal A colour is `true`; both B and the private roots have colour `false`. -/
def color (_C : Core A B) : A ⊕ (A ⊕ B) → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (fun _ => false))

theorem color_proper : TreeCut.ProperColor C.target C.color := by
  rintro (r | a | b) (s | a' | b') h
  · exact h.elim
  · simp [color]
  · cases h
  · simp [color]
  · exact (C.noAA a a' h).elim
  · simp [color]
  · cases h
  · simp [color]
  · exact (C.noBB b b' h).elim

end Core

/- The next two lemmas isolate the tree argument behind the port geometry. -/

/-- An outside vertex has at most one neighbour in a connected induced subtree. -/
theorem outside_neighbor_unique {C : SimpleGraph U} (hC : C.IsAcyclic)
    {N : Set U} (hN : (C.induce N).Connected) {y x z : U}
    (hy : y ∉ N) (hx : x ∈ N) (hz : z ∈ N) (hyx : C.Adj y x) (hyz : C.Adj y z) : x = z := by
  obtain ⟨p, hp⟩ := hN.exists_isPath ⟨x, hx⟩ ⟨z, hz⟩
  let e : C.induce N →g C := ⟨Subtype.val, fun {_ _} h => h⟩
  have hn : y ∉ (p.map e).support := by
    rw [Walk.support_map]
    intro hm
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hm
    exact hy (hv ▸ v.property)
  let q := Walk.cons hyx (p.map e)
  have hq : q.IsPath := (hp.map Subtype.coe_injective).cons hn
  have he := hC.eq_snd_of_adj_start hq hyz q.end_mem_support
  exact (by simpa only [q, Walk.snd_cons] using he.symm)

/-- A nonempty proper connected set has an edge to its complement. -/
theorem exists_boundary_edge {C : SimpleGraph U} (hC : C.Connected)
    {N : Set U} (hn : N.Nonempty) (hp : N ≠ Set.univ) :
    ∃ x ∈ N, ∃ y ∉ N, C.Adj x y := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem N).mp hp
  obtain ⟨p⟩ := hC x y
  obtain ⟨d, _, hd, he⟩ := p.exists_boundary_dart N hx hy
  exact ⟨d.fst, hd, d.snd, he, d.adj⟩

end Erdos571.CoronaFrontier

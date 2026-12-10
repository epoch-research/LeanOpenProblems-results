import Submission.SlotFacts
import Submission.RouteSelect
import Submission.Finish

/-! # Route closure demands and retire a target set of vertices -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos184.SlotRouting
open Gluing

variable {V S P : Type*} {G : SimpleGraph V}

/-- Finish a prepared family of paths using a route oracle. The count charges one piece per
single or paired base group, one per exceptional edge, and the cost of the bipartite residual. -/
theorem retire [Fintype S] [Fintype P] [Fintype V] {A : Finset V} {E : Finset (Sym2 V)}
    {bip m d len M B cap U : ℕ} {rel : V → V → Prop}
    (oracle : RouteOracle G A rel len M B cap)
    (one : S → PackedPath G) (left right : P → PackedPath G)
    (inside : ∀ i, ∀ v ∈ (base one left right i).walk.support, v ∈ A)
    (base_disj : Pairwise (fun i j ↦
      Disjoint (base one left right i).walk.edgeSet (base one left right j).walk.edgeSet))
    (apart : ∀ j, Disjoint (left j).walk.support.toFinset (right j).walk.support.toFinset)
    (coverage : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v →
      s(u,v) ∈ E ∨ ∃ i, s(u,v) ∈ (base one left right i).walk.edgeSet)
    (aligned : ∀ i, rel (source one left right i) (target one left right i))
    (one_load : ∀ v, (univ.filter (fun i ↦ (one i).src = v ∨ (one i).dst = v)).card ≤ m)
    (pair_load : ∀ v, (univ.filter (fun z : P × Bool ↦
      v ∈ (base one left right (.inr z)).walk.support)).card ≤ d)
    (hcap : m + 2*d ≤ cap) (hpos : 0 < cap)
    (hM : (Fintype.card S + 2*Fintype.card P)*len ≤ M) (hU : 2*M ≤ cap*U)
    (hB : U + 2*(len+1) ≤ B)
    (hbip : ∀ H : SimpleGraph V, H.IsBipartite → Reduction.Good H bip) :
    ∃ H ≤ G, Reduction.Good H (Fintype.card S + Fintype.card P + E.card + bip) ∧
      ∀ u ∈ A, ∀ v, G.Adj u v → H.Adj u v := by
  classical
  have ei := endpoints_inside one left right inside
  have hg (t : S ⊕ P) : (univ.filter (fun i : S ⊕ (P × Bool) ↦ group i = t)).card ≤ 2 := by
    cases t with
    | inl i => exact group_card (P := P) (.inl i)
    | inr j => exact group_card (S := S) (.inr (j,true))
  obtain ⟨q, hval, hdis, hgrp⟩ := Routes.select (U := U) oracle (source one left right)
    (target one left right) group (fun i ↦ (ei i).1) (fun i ↦ (ei i).2) aligned
    (fun _ _ ↦ same_group_separate one left right apart) (fun t ↦ by convert hg t using 1; congr 3)
    (fun v ↦ (endpoint_load one left right one_load pair_load v).trans hcap)
    hpos (by simpa only [card_slots] using hM) hU hB
  exact Gluing.finish one left right q inside base_disj apart coverage (fun i ↦ (hval i).isPath)
    (fun i ↦ (hval i).inside) (fun i ↦ (hval i).cross) hdis hgrp hbip

end Erdos184.SlotRouting
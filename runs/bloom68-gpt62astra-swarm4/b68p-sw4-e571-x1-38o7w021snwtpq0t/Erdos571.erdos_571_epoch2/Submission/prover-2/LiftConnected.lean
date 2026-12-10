import Submission.Indexed

/-!
# Connectivity of the two-apex lift

The path replacing any one base edge, together with its two spokes, connects
both apices. Every old vertex has a spoke, and every interior vertex lies on
a path prefix starting at an old vertex.
-/

namespace Erdos571.Rooted
open SimpleGraph Lift

namespace OG

private theorem reachable_of_pair_mem {X : Type} {edges : Set (Sym2 X)} {x y : X}
    (h : s(x, y) ∈ edges) : (fromEdgeSet edges).Reachable x y := by
  rw [reachable_fromEdgeSet_eq_reflTransGen_toRel]
  exact Relation.ReflTransGen.single h

variable {V E : Type} (T : OG V E) (k : ℕ)

private theorem apex_spoke (v : V) :
    (apexLift T.l T.r T.side k).Reachable (ua (T.side v)) (ux v) :=
  reachable_of_pair_mem (Or.inl ⟨v, rfl⟩)

private theorem apex_spot (e : E) (i : Fin (k + 1)) :
    (apexLift T.l T.r T.side k).Reachable (ux (T.l e)) (spot T.l T.r k e i) := by
  induction i using Fin.induction with
  | zero => simp [spot]
  | succ j ih => exact ih.trans (reachable_of_pair_mem (Or.inr ⟨(e, j), rfl⟩))

/-- One indexed edge suffices for connectivity: its lifted path joins the two sides. -/
theorem apex_connected_of_nonempty [Nonempty E] (hk : 0 < k) :
    (apexLift T.l T.r T.side k).Connected := by
  obtain ⟨e⟩ := ‹Nonempty E›
  let G := apexLift T.l T.r T.side k
  have hl : G.Reachable (ua false) (ux (T.l e)) := by
    simpa [G, T.hl] using T.apex_spoke k (T.l e)
  have hp : G.Reachable (ux (T.l e)) (ux (T.r e)) := by
    simpa [G, spot, hk.ne'] using T.apex_spot k e (Fin.last k)
  have hr : G.Reachable (ua true) (ux (T.r e)) := by
    simpa [G, T.hr] using T.apex_spoke k (T.r e)
  have ha (c : Bool) : G.Reachable (ua false) (ua c) := by
    cases c
    · exact Reachable.rfl
    · exact (hl.trans hp).trans hr.symm
  have hx (v : V) : G.Reachable (ua false) (ux v) :=
    (ha (T.side v)).trans (T.apex_spoke k v)
  apply (connected_iff_exists_forall_reachable G).2
  refine ⟨ua false, ?_⟩
  rintro (c | v | ⟨b, i⟩)
  · exact ha c
  · exact hx v
  · have hi : i.val + 1 < k := by omega
    simpa [spot, hi, ui] using
      (hx (T.l b)).trans (T.apex_spot k b ⟨i.val + 1, by omega⟩)

set_option linter.unusedVariables false in
/-- The connected-base interface. In fact, `apex_connected_of_nonempty` shows that
`hconn` is not needed once an indexed edge is present. -/
theorem apex_connected {V E : Type} [Nonempty E] (T : OG V E) (hconn : T.G.Connected)
    (k : ℕ) (hk : 0 < k) : (apexLift T.l T.r T.side k).Connected :=
  T.apex_connected_of_nonempty k hk

/-- The two sides of an oriented indexed graph form a proper two-coloring. -/
theorem G_bipartite : T.G.IsBipartite := by
  refine ⟨Coloring.mk (fun v => finTwoEquiv.symm (T.side v)) ?_⟩
  rintro u v ⟨⟨e, he⟩, _⟩
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [T.hl, T.hr]

end OG

/-- Forgetting the orientation of an `OMap` gives ordinary subgraph containment. -/
theorem OMap.contains {V E U F : Type} {T : OG V E} {H : OG U F}
    (f : OMap T H) : T.G ⊑ H.G := by
  refine ⟨⟨⟨f.v, ?_⟩, f.v.injective⟩⟩
  rintro x y ⟨⟨b, hb⟩, hne⟩
  refine ⟨⟨f.e b, ?_⟩, f.v.injective.ne hne⟩
  change s(H.l (f.e b), H.r (f.e b)) = s(f.v x, f.v y)
  rw [f.left, f.right]
  exact congrArg (Sym2.map f.v) hb

end Erdos571.Rooted

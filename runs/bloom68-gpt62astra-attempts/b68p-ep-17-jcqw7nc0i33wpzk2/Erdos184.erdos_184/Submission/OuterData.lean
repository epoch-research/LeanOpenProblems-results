import Submission.Region

namespace EG184

abbrev Trip := ℕ × ℕ × ℕ
namespace Trip
abbrev x (t : Trip) := t.1
abbrev b (t : Trip) := t.2.1
abbrev y (t : Trip) := t.2.2
abbrev verts (t : Trip) : List ℕ := [t.x, t.b, t.y]
abbrev edges (t : Trip) : Multiset Edge := ↑(pathEdges t.verts)
end Trip

structure QuotientData (g : Region) where
  V : Finset ℕ
  E : Finset Edge
  valid : Valid V E
  fiber : ℕ → Finset ℕ
  fiber_form : ∀ v ∈ V, (fiber v = {v} ∧ (v ∉ g.W ∨ v ∈ g.T)) ∨ fiber v ∈ g.us
  fiber_disjoint : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → Disjoint (fiber v) (fiber w)
  port : ℕ → Edge → ℕ
  port_mem : ∀ e ∈ E, ∀ v ∈ e, port v e ∈ fiber v
  lift : Edge → Edge
  lift_eq : ∀ u v, ed u v ∈ E → lift (ed u v) = ed (port u (ed u v)) (port v (ed u v))
  lift_nondiag : ∀ e ∈ E, ¬(lift e).IsDiag
  load : ∀ U ∈ g.us, ∀ w ∈ U, (E.filter fun e => w ∈ lift e).card ≤ g.D

structure TripleData (g : Region) where
  tr : Finset Trip
  ports : ∀ t ∈ tr, t.x ≠ t.y ∧ t.b ∈ g.X ∧ ∃ U ∈ g.us, t.x ∈ U ∧ t.y ∈ U
  load : ∀ v, (tr.filter fun t => v = t.x ∨ v = t.y).card ≤ g.D
  center : ∀ U ∈ g.us, ∀ b, (tr.filter fun t => t.b = b ∧ t.x ∈ U).card ≤ U.card

structure OuterData (g : Region) where
  Q : QuotientData g
  P : TripleData g
  smaller : Q.V.card < g.m
  loss : g.s ≤ 2*(g.m - Q.V.card)
  account : (Q.E.val.map Q.lift) + (∑ t ∈ P.tr, t.edges) + (between g.F g.W g.Z).val = g.outer.val

end EG184

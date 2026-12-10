import Mathlib

/-!
# Exchanging a spoke of a simple path

The path inventory is a multiset: this both records edge multiplicities exactly
and permits several temporary paths of length zero. We orient each path, because
only its starting vertex is used in the transfer argument.
-/

open SimpleGraph

universe u
namespace Weighted184.PathDecomp

variable {V : Type u} {G : SimpleGraph V}

/-- One oriented simple path with its endpoints bundled. -/
structure Strand (G : SimpleGraph V) where
  start : V
  stop : V
  path : G.Walk start stop
  simple : path.IsPath

namespace Strand

def edges (a : Strand G) : Multiset (Sym2 V) := a.path.edges

def idle (G : SimpleGraph V) (x : V) : Strand G :=
  ⟨x, x, .nil, Walk.IsPath.nil⟩

@[simp] theorem idle_start (x : V) : (idle G x).start = x := rfl
@[simp] theorem idle_edges (x : V) : (idle G x).edges = 0 := rfl

/-- Factor before the edge entering `u`. Reversing the prefix preserves
simplicity because it permutes the vertices of the original path. -/
private theorem pivot {x b u : V} (p : G.Walk x b) (hp : p.IsPath)
    (h : G.Adj u x) (hu : u ∈ p.support) :
    ∃ (w : V) (_ : G.Adj u w) (q : G.Walk w b) (_ : q.IsPath) (r : Multiset (Sym2 V)),
      (p.edges : Multiset _) = s(u,w) ::ₘ r ∧ (q.edges : Multiset _) = s(u,x) ::ₘ r := by
  classical
  let l := p.takeUntil u hu
  let t := p.dropUntil u hu
  have hwu := Walk.adj_penultimate (p := l) (Walk.not_nil_of_ne h.ne.symm)
  let pre := l.dropLast
  have hsplit : pre.append (Walk.cons hwu t) = p := by
    rw [← Walk.concat_append]
    simpa only [pre, Walk.concat_dropLast] using p.take_spec hu
  let q := pre.reverse.append (Walk.cons h.symm t)
  have hnodup : (pre.support ++ t.support).Nodup := by
    simpa only [← hsplit, Walk.support_append, Walk.support_cons, List.tail_cons] using hp.support_nodup
  have hq : q.IsPath := by
    apply Walk.IsPath.mk'
    simpa only [q, Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_reverse] using
      ((List.reverse_perm pre.support).append_right t.support).nodup_iff.mpr hnodup
  refine ⟨_, hwu.symm, q, hq, (pre.edges : Multiset (Sym2 V)) + (t.edges : Multiset (Sym2 V)), ?_, ?_⟩
  · rw [← hsplit, Walk.edges_append, Walk.edges_cons, ← Multiset.coe_add]
    change _ + (s(_,u) ::ₘ (t.edges : Multiset _)) = _
    rw [Multiset.add_cons, Sym2.eq_swap (a := l.penultimate) (b := u)]
  · dsimp only [q]
    rw [Walk.edges_append, Walk.edges_cons, Walk.edges_reverse, ← Multiset.coe_add, Multiset.coe_reverse]
    change _ + (s(x,u) ::ₘ (t.edges : Multiset _)) = _
    rw [Multiset.add_cons, Sym2.eq_swap (a := x) (b := u)]

/-- Either the new edge extends the path, or exchanging it releases one old
edge at `u` and gives a new path starting at that edge's other end. -/
theorem extend_or_pivot (a : Strand G) {u : V} (h : G.Adj u a.start) :
    (∃ b : Strand G, b.start = u ∧ b.edges = s(u,a.start) ::ₘ a.edges) ∨
      ∃ (w : V) (_ : G.Adj u w) (b : Strand G) (r : Multiset (Sym2 V)),
        b.start = w ∧ a.edges = s(u,w) ::ₘ r ∧ b.edges = s(u,a.start) ::ₘ r := by
  classical
  by_cases hu : u ∈ a.path.support
  · obtain ⟨w, hw, q, hq, r, he, he'⟩ := pivot a.path a.simple h hu
    exact Or.inr ⟨w, hw, ⟨w, a.stop, q, hq⟩, r, rfl, he, he'⟩
  · exact Or.inl ⟨⟨u, a.stop, Walk.cons h a.path, a.simple.cons hu⟩, rfl, by simp [edges]⟩

end Strand

/-- All edges with multiplicity, so equality to `G.edgeFinset.val` means
both coverage and absence of overlap. -/
def inventory (D : Multiset (Strand G)) : Multiset (Sym2 V) := D.bind Strand.edges

def starts (D : Multiset (Strand G)) : Multiset V := D.map Strand.start

@[simp] theorem inventory_cons (a : Strand G) (D : Multiset (Strand G)) :
    inventory (a ::ₘ D) = a.edges + inventory D := Multiset.cons_bind ..

@[simp] theorem starts_cons (a : Strand G) (D : Multiset (Strand G)) :
    starts (a ::ₘ D) = a.start ::ₘ starts D := Multiset.map_cons ..

@[simp] theorem card_starts (D : Multiset (Strand G)) : (starts D).card = D.card :=
  Multiset.card_map ..

end Weighted184.PathDecomp

import Submission.Ribbon184

/-! Closing one ribbon. Separate the two endpoints from the interiors of the
vertex lists, so the common stop is used only once when the lists are joined. -/
namespace EG184.Closing
set_option linter.style.openClassical false
open scoped Classical
universe u
variable {V : Type u}

/-- Cutting a vertex list at `z` splits its edge list with no missing edge. -/
private theorem line_join (a : List V) (z : V) (b : List V) :
    lineEdges (a ++ z :: b) = lineEdges (a ++ [z]) ++ lineEdges (z :: b) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    cases a with
    | nil => rfl
    | cons y a => exact congrArg (s(x,y) :: ·) ih

private theorem line_reverse (p : List V) : lineEdges p.reverse = (lineEdges p).reverse := by
  induction p using List.twoStepInduction with
  | nil => rfl
  | singleton x => rfl
  | cons_cons x y t _ ih =>
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append, line_join]
    change lineEdges (t.reverse ++ [y]) ++ [s(y,x)] = (s(x,y) :: lineEdges (y :: t)).reverse
    rw [← List.reverse_cons, ih y, Sym2.eq_swap (a := y) (b := x), List.reverse_cons]

private theorem edges_join (a : List V) (z : V) (b : List V) :
    edgeListSet (a ++ z :: b) = edgeListSet (a ++ [z]) ∪ edgeListSet (z :: b) := by
  classical
  simp only [edgeListSet, line_join a z b, List.toFinset_append]

private theorem edges_reverse (q : List V) : edgeListSet q.reverse = edgeListSet q := by
  classical
  simp only [edgeListSet, line_reverse, List.toFinset_reverse]

/-- Even a one-excursion ribbon has an interior vertex, the center of its
last excursion. -/
private theorem word_form (p : Ribbon V) (h : p.run ≠ []) :
    ∃ a : List V, p.word = p.start :: (a ++ [p.stop]) ∧ 0 < a.length := by
  rcases List.eq_nil_or_concat' p.run with he | ⟨l, ⟨m,z⟩, he⟩
  · exact (h he).elim
  · refine ⟨(l.flatMap fun v => [v.1,v.2]) ++ [m], ?_, by simp⟩
    simp [Ribbon.word, Ribbon.stop, he, List.append_assoc]

private theorem path_form {q : List V} {x z : V} (hn : x ≠ z)
    (hs : q.head? = some x) (ht : q.getLast? = some z) : ∃ b : List V, q = x :: (b ++ [z]) := by
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hs
  rcases List.eq_nil_or_concat' l with rfl | ⟨b, y, rfl⟩
  · exact (hn (Option.some.inj ht)).elim
  · change ((x :: b) ++ [y]).getLast? = some z at ht
    rw [List.getLast?_concat] at ht
    exact ⟨b, Option.some.inj ht ▸ rfl⟩

variable {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P}

/-- The ribbon followed by the return in reverse order is a simple cycle.
Its edge set is exactly the union, including when the return is a single edge. -/
theorem ribbon_cycle {p : Ribbon V} (good : RibbonOK F p) {q : List V}
    (src : q.head? = some p.start) (dst : q.getLast? = some p.stop) (simple : q.Nodup)
    (inter : ∀ v ∈ q, v ∈ p.word → v = p.start ∨ v = p.stop) :
    CycleSet (p.edges ∪ edgeListSet q) := by
  classical
  obtain ⟨a, hw, ha⟩ := word_form p good.nonempty
  have hm := good.simple
  rw [hw] at hm inter
  have hn : p.start ≠ p.stop := fun he => (List.nodup_cons.mp hm).1 (by simp [he])
  obtain ⟨b, rfl⟩ := path_form hn src dst
  have hx : p.start ∉ b := fun h => (List.nodup_cons.mp simple).1 (List.mem_append_left _ h)
  have hz : p.stop ∉ b := fun h => simple.of_cons.disjoint h (List.mem_singleton_self _)
  have nd : ((p.start :: (a ++ [p.stop])) ++ b.reverse).Nodup := by
    refine hm.append (List.nodup_reverse.mpr simple.of_cons.of_append_left) ?_
    intro v hv hv'
    have hb := List.mem_reverse.mp hv'
    rcases inter v (List.mem_cons_of_mem _ (List.mem_append_left _ hb)) hv with he | he
    · exact hx (he ▸ hb)
    · exact hz (he ▸ hb)
  refine ⟨p.start, a ++ p.stop :: b.reverse, by simpa [List.append_assoc] using nd, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_reverse]; omega
  · have back : edgeListSet (p.stop :: (b.reverse ++ [p.start])) =
        edgeListSet (p.start :: (b ++ [p.stop])) := by
      simpa using edges_reverse (p.start :: (b ++ [p.stop]))
    rw [Ribbon.edges, hw, ← back]
    simpa only [List.cons_append, List.append_assoc] using
      (edges_join (p.start :: a) p.stop (b.reverse ++ [p.start])).symm

end EG184.Closing
